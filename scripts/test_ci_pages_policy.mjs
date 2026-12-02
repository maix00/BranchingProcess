import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import test from "node:test";

import {
  choosePagesPath,
  classifySitePaths,
  hasSuccessfulRequiredCheck,
  isMatchingCheckReportArtifact,
  isFullSuccessfulMainReport,
  isTrustedMainBuildRun,
  reusableRunEvidence,
  validationArtifactName,
} from "./ci-pages-policy.mjs";

const repository = "maix00/BranchingProcess";
const sha = "a".repeat(40);
const runId = 1234;
const runAttempt = 2;

test("Pages deploy runs after reused validation only when the build succeeded", () => {
  const workflow = readFileSync(new URL("../.github/workflows/pages.yml", import.meta.url), "utf8");
  assert.match(workflow, /^  deploy:\n    needs: build\n    if: always\(\) && needs\.build\.result == 'success'\n/m);
});

test("classifies site, Lean, workflow and dependency inputs for Pages", () => {
  assert.equal(classifySitePaths(["docs/visualizer/index.html"]).publish, true);
  assert.equal(classifySitePaths(["docs/site/catalogue.json"]).publish, true);
  assert.equal(classifySitePaths(["Probability/Branching.lean"]).publish, true);
  assert.equal(classifySitePaths([".github/workflows/build.yml"]).publish, true);
  assert.equal(classifySitePaths(["lake-manifest.json"]).publish, true);
  assert.equal(classifySitePaths([".gitmodules"]).publish, true);
  assert.equal(classifySitePaths(["Vendor/Mathlib"]).publish, true);
  assert.equal(classifySitePaths(["Custom/Module.lean"]).publish, true);
  assert.equal(classifySitePaths(["README.md"]).publish, false);
});

test("uncertain path classification requires full validation even if evidence exists", () => {
  assert.deepEqual(choosePagesPath({ eventName: "workflow_run", pathsKnown: false, paths: [], reusableEvidence: true }), {
    publish: true,
    reuse: false,
    fullValidation: true,
    reason: "changed paths could not be determined",
  });
});

test("manual publication on main always performs full validation", () => {
  const plan = choosePagesPath({ eventName: "workflow_dispatch", ref: "refs/heads/main", reusableEvidence: true });
  assert.equal(plan.publish, true);
  assert.equal(plan.fullValidation, true);
  assert.equal(plan.reuse, false);
  assert.equal(choosePagesPath({ eventName: "workflow_dispatch", ref: "refs/heads/topic" }).publish, false);
});

test("unrelated commits do not start a Pages publication", () => {
  const plan = choosePagesPath({ eventName: "workflow_run", pathsKnown: true, paths: ["README.md"], reusableEvidence: false });
  assert.equal(plan.publish, false);
  assert.equal(plan.fullValidation, false);
});

test("only the same successful trusted main build can supply a report", () => {
  const run = {
    id: runId,
    name: "Lean build",
    path: ".github/workflows/build.yml",
    event: "push",
    head_branch: "main",
    status: "completed",
    conclusion: "success",
    head_sha: sha,
    repository: { full_name: repository },
    head_repository: { full_name: repository },
  };
  assert.equal(isTrustedMainBuildRun(run, repository), true);
  assert.equal(isTrustedMainBuildRun({ ...run, path: ".github/workflows/build.yml@refs/heads/main" }, repository), true);
  assert.equal(isTrustedMainBuildRun({ ...run, event: "pull_request" }, repository), false);
  assert.equal(isTrustedMainBuildRun({ ...run, head_branch: "topic" }, repository), false);
  assert.equal(isTrustedMainBuildRun({ ...run, conclusion: "failure" }, repository), false);

  assert.equal(hasSuccessfulRequiredCheck([{
    name: "Lake build",
    conclusion: "success",
    steps: [{ name: "Unified required checks", conclusion: "success" }],
  }]), true);
  assert.equal(hasSuccessfulRequiredCheck([{
    name: "Lake build",
    conclusion: "success",
    steps: [{ name: "Unified required checks", conclusion: "failure" }],
  }]), false);
});

test("report artifact must be unexpired and attached to the exact run and SHA", () => {
  const run = { id: runId, head_sha: sha };
  const name = `lean-check-report-${sha}-${runAttempt}`;
  assert.equal(isMatchingCheckReportArtifact({
    name,
    expired: false,
    workflow_run: { id: runId, head_sha: sha, head_branch: "main" },
  }, run, name), true);
  assert.equal(isMatchingCheckReportArtifact({
    name,
    expired: false,
    workflow_run: { id: 999, head_sha: sha, head_branch: "main" },
  }, run, name), false);
  assert.equal(isMatchingCheckReportArtifact({ name, expired: true, workflow_run: { id: runId, head_sha: sha, head_branch: "main" } }, run, name), false);
});

test("run evidence requires the named successful check and matching artifact", () => {
  const run = {
    id: runId,
    run_attempt: runAttempt,
    name: "Lean build",
    path: ".github/workflows/build.yml",
    event: "push",
    head_branch: "main",
    status: "completed",
    conclusion: "success",
    head_sha: sha,
    repository: { full_name: repository },
    head_repository: { full_name: repository },
  };
  const jobs = [{
    name: "Lake build",
    conclusion: "success",
    steps: [{ name: "Unified required checks", conclusion: "success" }],
  }];
  const artifact = {
    name: validationArtifactName(run),
    expired: false,
    workflow_run: { id: runId, head_sha: sha, head_branch: "main" },
  };
  assert.equal(reusableRunEvidence({ run, jobs, artifact, repository, sourceSha: sha }), true);
  assert.equal(reusableRunEvidence({ run, jobs: [], artifact, repository, sourceSha: sha }), false);
  assert.equal(reusableRunEvidence({ run, jobs, artifact, repository, sourceSha: "9".repeat(40) }), false);
});

test("check report binds full scope, exact commit, toolchain and Mathlib revision", () => {
  const expected = { commitSha: sha, toolchain: "lean-toolchain-pin", mathlibSha: "e".repeat(40) };
  const report = {
    commit: sha,
    scope: "full",
    returncode: 0,
    reasons: ["main integration"],
    toolchain: expected.toolchain,
    mathlib: expected.mathlibSha,
  };
  assert.equal(isFullSuccessfulMainReport(report, expected), true);
  assert.equal(isFullSuccessfulMainReport({ ...report, scope: "related" }, expected), false);
  assert.equal(isFullSuccessfulMainReport({ ...report, returncode: 1 }, expected), false);
  assert.equal(isFullSuccessfulMainReport({ ...report, commit: "9".repeat(40) }, expected), false);
  assert.equal(isFullSuccessfulMainReport({ ...report, toolchain: "other-toolchain" }, expected), false);
  assert.equal(isFullSuccessfulMainReport({ ...report, mathlib: "9".repeat(40) }, expected), false);
});

test("missing or rejected check report falls back to full validation", () => {
  const plan = choosePagesPath({
    eventName: "workflow_run",
    pathsKnown: true,
    paths: ["docs/visualizer/index.html"],
    reusableEvidence: false,
  });
  assert.equal(plan.publish, true);
  assert.equal(plan.reuse, false);
  assert.equal(plan.fullValidation, true);
});
