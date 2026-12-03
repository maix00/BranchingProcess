import fs from "node:fs";
import { execFileSync } from "node:child_process";
import path from "node:path";
import { fileURLToPath } from "node:url";

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const workflowPath = ".github/workflows/build.yml";
const requiredJob = "Lake build";
const requiredStep = "Unified required checks";

const relevantPrefixes = [
  ".github/actions/prepare-lean/",
  ".github/workflows/",
  "Algebra/",
  "Analysis/",
  "Combinatorics/",
  "LinearAlgebra/",
  "MeasureTheory/",
  "Order/",
  "Probability/",
  "Topology/",
  "Vendor/",
  "docs/visualizer/",
  "docs/proofs/",
  "docs/site/",
  "scripts/",
];

const relevantFiles = new Set([
  "lakefile.toml",
  "lake-manifest.json",
  "lean-toolchain",
  ".gitmodules",
]);

function normalizePath(value) {
  return String(value).replaceAll("\\", "/").replace(/^\.\//, "");
}

function normalizeWorkflowPath(value) {
  return String(value ?? "").split("@", 1)[0];
}

export function classifySitePaths(paths, pathsKnown = true) {
  if (!pathsKnown) {
    return { publish: true, matched: [], reason: "changed paths could not be determined" };
  }

  const matched = [...new Set(paths.map(normalizePath))].filter((file) =>
    file.endsWith(".lean") || relevantFiles.has(file) || relevantPrefixes.some((prefix) => file.startsWith(prefix)),
  );
  return {
    publish: matched.length > 0,
    matched,
    reason: matched.length > 0 ? "site or Lean inputs changed" : "no site inputs changed",
  };
}

export function isTrustedMainBuildRun(run, repository) {
  return Boolean(
    run &&
      run.name === "Lean build" &&
      normalizeWorkflowPath(run.path) === workflowPath &&
      run.event === "push" &&
      run.head_branch === "main" &&
      run.status === "completed" &&
      run.conclusion === "success" &&
      run.repository?.full_name === repository &&
      run.head_repository?.full_name === repository &&
      /^[0-9a-f]{40}$/.test(run.head_sha ?? ""),
  );
}

export function hasSuccessfulRequiredCheck(jobs) {
  return (jobs ?? []).some((job) =>
    job.name === requiredJob &&
    job.conclusion === "success" &&
    (job.steps ?? []).some((step) => step.name === requiredStep && step.conclusion === "success"),
  );
}

export function isMatchingCheckReportArtifact(artifact, run, expectedName) {
  return Boolean(
    artifact &&
      artifact.name === expectedName &&
      artifact.expired === false &&
      String(artifact.workflow_run?.id) === String(run.id) &&
      artifact.workflow_run?.head_sha === run.head_sha &&
      artifact.workflow_run?.head_branch === "main",
  );
}

export function validationArtifactName(run) {
  return `lean-check-report-${run.head_sha}-${Number(run.run_attempt)}`;
}

export function reusableRunEvidence({ run, jobs, artifact, repository, sourceSha }) {
  return Boolean(
    run?.head_sha === sourceSha &&
      isTrustedMainBuildRun(run, repository) &&
      hasSuccessfulRequiredCheck(jobs) &&
      isMatchingCheckReportArtifact(artifact, run, validationArtifactName(run)),
  );
}

export function isFullSuccessfulMainReport(report, { commitSha, toolchain, mathlibSha }) {
  return Boolean(
    report &&
      report.commit === commitSha &&
      report.scope === "full" &&
      report.returncode === 0 &&
      report.reasons?.includes("main integration") &&
      report.toolchain === toolchain &&
      report.mathlib === mathlibSha,
  );
}

export function choosePagesPath({ eventName, ref, pathsKnown, paths, reusableEvidence }) {
  if (eventName === "workflow_dispatch") {
    return ref === "refs/heads/main"
      ? { publish: true, reuse: false, fullValidation: true, reason: "manual dispatch" }
      : { publish: false, reuse: false, fullValidation: false, reason: "manual dispatch outside main" };
  }

  const change = classifySitePaths(paths, pathsKnown);
  if (!change.publish) {
    return { publish: false, reuse: false, fullValidation: false, reason: change.reason };
  }
  if (!pathsKnown) {
    return { publish: true, reuse: false, fullValidation: true, reason: change.reason };
  }
  if (reusableEvidence) {
    return { publish: true, reuse: true, fullValidation: false, reason: "same-commit Lean validation verified" };
  }
  return { publish: true, reuse: false, fullValidation: true, reason: change.reason };
}

function git(...args) {
  return execFileSync("git", args, { cwd: root, encoding: "utf8" }).trim();
}

function writeOutputs(values) {
  const lines = Object.entries(values).map(([key, value]) => `${key}=${String(value)}`);
  if (process.env.GITHUB_OUTPUT) fs.appendFileSync(process.env.GITHUB_OUTPUT, `${lines.join("\n")}\n`);
  console.log(lines.join("\n"));
}

function changedPaths(commitSha) {
  const parents = git("rev-list", "--parents", "-n", "1", commitSha).split(/\s+/).slice(1);
  if (parents.length > 0) return git("diff", "--name-only", parents[0], commitSha).split("\n").filter(Boolean);
  return git("diff-tree", "--root", "--no-commit-id", "--name-only", "-r", commitSha).split("\n").filter(Boolean);
}

function classifyCommand() {
  const eventName = process.env.GITHUB_EVENT_NAME ?? "";
  const event = JSON.parse(fs.readFileSync(process.env.GITHUB_EVENT_PATH, "utf8"));
  const run = event.workflow_run;
  const sourceSha = run?.head_sha ?? process.env.GITHUB_SHA ?? "";

  if (eventName === "workflow_dispatch") {
    writeOutputs({ publish: "true", paths_known: "false", source_sha: sourceSha, classification: "manual" });
    return;
  }

  try {
    if (!/^[0-9a-f]{40}$/.test(sourceSha)) throw new Error("workflow run has no valid head SHA");
    const paths = changedPaths(sourceSha);
    const change = classifySitePaths(paths);
    writeOutputs({
      publish: String(change.publish),
      paths_known: "true",
      source_sha: sourceSha,
      classification: change.reason,
    });
  } catch (error) {
    const fallbackSha = /^[0-9a-f]{40}$/.test(sourceSha) ? sourceSha : process.env.GITHUB_SHA ?? "";
    writeOutputs({
      publish: "true",
      paths_known: "false",
      source_sha: fallbackSha,
      classification: `uncertain; require full validation (${error.message})`,
    });
  }
}

function verifyCheckReportCommand(filePath) {
  let reusable = false;
  try {
    const report = JSON.parse(fs.readFileSync(filePath, "utf8"));
    const commitSha = git("rev-parse", "HEAD");
    if (commitSha !== process.env.EXPECTED_COMMIT_SHA) throw new Error("checkout SHA differs from the workflow-run SHA");
    const expected = {
      commitSha,
      toolchain: fs.readFileSync(path.join(root, "lean-toolchain"), "utf8").trim(),
      mathlibSha: JSON.parse(git("show", "HEAD:lake-manifest.json")).packages.find(p => p.name === "mathlib").rev,
    };
    reusable = isFullSuccessfulMainReport(report, expected);
    if (!reusable) console.warn("Check report did not confirm the exact full main Lean build");
  } catch (error) {
    console.warn(`Check report could not be verified; a full validation will run: ${error.message}`);
  }
  writeOutputs({ reusable: String(reusable) });
}

async function apiGet(url) {
  const base = process.env.GITHUB_API_URL ?? "https://api.github.com";
  const response = await fetch(`${base}${url}`, {
    headers: {
      Accept: "application/vnd.github+json",
      Authorization: `Bearer ${process.env.GH_TOKEN}`,
      "X-GitHub-Api-Version": "2022-11-28",
    },
  });
  if (!response.ok) throw new Error(`GitHub API ${url} returned ${response.status}`);
  return response.json();
}

async function verifyRunEvidenceCommand() {
  try {
    const event = JSON.parse(fs.readFileSync(process.env.GITHUB_EVENT_PATH, "utf8"));
    const eventRun = event.workflow_run;
    if (!eventRun?.id) throw new Error("workflow_run payload has no run ID");
    const [owner, repoName] = String(process.env.GITHUB_REPOSITORY ?? "").split("/");
    if (!owner || !repoName || !process.env.GH_TOKEN) throw new Error("repository or Actions read token is missing");
    const prefix = `/repos/${encodeURIComponent(owner)}/${encodeURIComponent(repoName)}/actions/runs/${eventRun.id}`;
    const [run, jobsResponse, artifactsResponse] = await Promise.all([
      apiGet(prefix),
      apiGet(`${prefix}/jobs?filter=latest&per_page=100`),
      apiGet(`${prefix}/artifacts?per_page=100`),
    ]);
    const runAttempt = Number(run.run_attempt);
    const artifactName = validationArtifactName(run);
    const artifact = (artifactsResponse.artifacts ?? []).find((candidate) => candidate.name === artifactName);
    const candidate = reusableRunEvidence({
      run,
      jobs: jobsResponse.jobs,
      artifact,
      repository: process.env.GITHUB_REPOSITORY,
      sourceSha: process.env.SOURCE_SHA,
    });
    if (!candidate) throw new Error("the run, required check or report artifact did not match the trusted main commit");
    writeOutputs({ candidate: "true", artifact_name: artifactName, run_attempt: runAttempt });
  } catch (error) {
    console.warn(`Lean validation reuse rejected; a full validation will run: ${error.message}`);
    writeOutputs({ candidate: "false" });
  }
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const [command, argument] = process.argv.slice(2);
  if (command === "classify") classifyCommand();
  else if (command === "verify-check-report" && argument) verifyCheckReportCommand(argument);
  else if (command === "verify-run-evidence") await verifyRunEvidenceCommand();
  else {
    console.error("usage: ci-pages-policy.mjs classify | verify-run-evidence | verify-check-report FILE");
    process.exitCode = 2;
  }
}
