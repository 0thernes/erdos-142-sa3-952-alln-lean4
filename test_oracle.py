"""Regression tests for the finite oracle, including damaged inputs."""
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import verify_sa3_allN_oracle as oracle


class ReplayTests(unittest.TestCase):
    def test_exceptional_quadruples(self):
        for (p, q, r), w in oracle.SPECIAL_GAPS.items():
            for a, b, c in ((p, q, r), (r, q, p)):
                self.assertEqual(oracle.quad_weight(2, 2+3*a, 2+3*(a+b), 2+3*(a+b+c)), w)
        self.assertEqual(oracle.quad_weight(0, 1, 2, 7), 0)

    def test_triple_ratio_classes(self):
        for (p, q), tag in oracle.TRIPLES.items():
            self.assertEqual(oracle.triple(0, 5*q, 5*(p+q)), tag)
        self.assertEqual(oracle.triple(0, 1, 6), 3)

    def test_broken_transcripts(self):
        text = (oracle.ROOT / "AXIOMS.txt").read_text(encoding="utf-8")
        expect = oracle.ROOT / "VerifyAxioms.lean"
        with tempfile.TemporaryDirectory() as tmp, patch.object(oracle, "ROOT", Path(tmp)):
            (Path(tmp) / "VerifyAxioms.lean").write_bytes(expect.read_bytes())
            f = Path(tmp) / "AXIOMS.txt"
            for bad in (text[:-10], text+text.splitlines()[0]+"\n",
                        text.replace("propext", "unknown", 1),
                        text.replace("propext", "propext, propext", 1),
                        text.replace("y952_empty", "y952_perm", 1),
                        text.replace("]", "] extra", 1)):
                f.write_text(bad, encoding="utf-8")
                with self.assertRaises(ValueError):
                    oracle.check_axioms_file()

    def test_receipt_changes(self):
        receipt = (oracle.ROOT / "oracle_receipt.json").read_text(encoding="utf-8")
        x = json.loads(receipt)
        values = [x[k] for k in ("exhaustive_small_N", "lean_hygiene", "axioms_audit")]
        oracle.verify_receipt(receipt, *values)
        for bad in (receipt.replace("27624", "27623"), receipt.replace("149539", "false"),
                    receipt.replace("ALL_PASSED", "INCOMPLETE"),
                    receipt.replace("true", "1"), receipt.replace("2026-", "0000-"),
                    receipt.replace("{", '{"status":"ALL_PASSED",', 1)):
            with self.assertRaises(ValueError):
                oracle.verify_receipt(bad, *values)


if __name__ == "__main__":
    unittest.main()
