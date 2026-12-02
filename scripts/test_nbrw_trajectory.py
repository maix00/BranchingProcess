"""Small raw-data contract checks; no plotting or website import."""
import json
import math
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'simulation/src'))
from branchingprocess_sim.trajectory import export_trajectories


class TrajectoryTests(unittest.TestCase):
    def test_initial_value_is_data_and_positive_observations_are_preserved(self):
        with tempfile.TemporaryDirectory() as directory:
            output=Path(directory)
            data=export_trajectories(output,'source-fixture',16,3,17,[0,0.5])
            self.assertEqual(data['schema'],'frontier-trajectory-v1')
            self.assertEqual(json.loads((output/'trajectory.json').read_text()),data)
            self.assertTrue((output/'schema.json').is_file())
            for case in data['cases']:
                initial=case['observations'][0]
                self.assertEqual(initial['scaled_time'],0)
                self.assertEqual(initial['scaled_frontier_positions'],[0,0,0])
                self.assertNotIn('theoretical_limit',initial)
                self.assertEqual([{key:value for key,value in row.items() if key!='actual_scaled_time'} for row in case['observations'][1:]],case['run']['observations'])
                for row in case['observations']:
                    self.assertAlmostEqual(row['actual_scaled_time'],row['generation']/math.log(16)**3)
                self.assertEqual(len(case['run']['randomness']['replicate_seeds']),3)
                self.assertEqual(case['frames'],[])

    def test_seeded_raw_histories_reproduce_without_plotting_dependencies(self):
        with tempfile.TemporaryDirectory() as directory:
            first=export_trajectories(Path(directory)/'first','fixture',16,3,17,[0.5])
            second=export_trajectories(Path(directory)/'second','fixture',16,3,17,[0.5])
            for item in [first,second]:
                item['cases'][0]['run']['cost'].pop('elapsed_seconds')
            self.assertEqual(first,second)


if __name__=='__main__':
    unittest.main()
