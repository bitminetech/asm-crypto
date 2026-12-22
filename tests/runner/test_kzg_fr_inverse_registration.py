#!/usr/bin/env python3
"""Check that the KZG scalar-field inverse receipt authorizes only the inverse routine."""

from dataclasses import replace
import json
import os
from subprocess import CompletedProcess
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
from hmac_equal import (KZG_FR_CANONICAL, KZG_FR_INVERSE, KZG_FR_POW, evidence,
                        expected_statement, fresh_kzg_scalar_replay, source_digest)
import check_kzg_fr_inverse_qualified_images as linked
from tick_tables import ISAS, table

ROOT = Path(__file__).resolve().parents[2]
LEAF = "crypto_kzg_fr_inverse"
SIBLING = "crypto_kzg_fr_pow"
CALLER = "crypto_kzg_recover_cells_and_kzg_proofs"


class KzgFrInverseRegistrationTests(unittest.TestCase):
    def test_ci_runs_the_registered_proof(self):
        ci = (ROOT / ".github/workflows/ci.yml").read_text()
        job = ci.split("  kzg-fr-inverse-proofs:\n", 1)[1].split("\n  kzg-fr-to-bytes-proofs:", 1)[0]
        self.assertIn("tests/runner/check_kzg_fr_inverse_supporting_proofs.sh", job)
        self.assertIn("hmac_equal.py check --kzg-fr-inverse", job)
        self.assertIn("vars.KZG_FR_INVERSE_EXPECTED_MANIFEST_B64", job)
        self.assertIn("vars.KZG_FR_INVERSE_EXPECTED_MANIFEST_SHA256", job)
        self.assertNotIn("if: vars.KZG_FR_INVERSE_EXPECTED_MANIFEST", job)
        pins = (ROOT / ".github/workflows/arm64-equal-pin.yml").read_text()
        self.assertNotIn("if: vars.KZG_FR_INVERSE_EXPECTED_MANIFEST", pins)
        self.assertIn("hmac_equal.py verify --kzg-fr-inverse", pins)
        self.assertIn("name: kzg-fr-inverse-equal-checked", pins)

    def test_claim_matches_scope(self):
        scope = json.loads((ROOT / "lean/verification-scope.json").read_text())["kzg_fr_inverse_equal"]
        self.assertEqual(KZG_FR_INVERSE.claims, {
            target: {"profile": entry["abi"], "theorems": entry["theorems"]}
            for target, entry in scope["targets"].items()
        })
        self.assertEqual(len(KZG_FR_INVERSE.claims), 13)
        for target in scope["targets"].values():
            self.assertEqual(target["entries"], [LEAF])
            self.assertTrue(all((ROOT / path).is_file() for path in target["statement_modules"].values()))
        self.assertNotIn(SIBLING.removeprefix("crypto_"), expected_statement(KZG_FR_INVERSE))

    def test_supporting_evidence_requires_fresh_audits_and_quiet_logs(self):
        proof = replace(KZG_FR_INVERSE, check_artifacts=lambda *_: {"image": ("linked",)})
        claims = sorted(proof.theorems)
        rv = next(claim for claim in claims if ".RISCV64." in claim)
        header = "Replaying 1 audited declarations and their dependencies in a fresh kernel"
        axioms = [f"AXIOMS PASS {claim}: [propext, Quot.sound, Classical.choice]" for claim in claims]
        sail = f"SAIL CLAIM PASS {rv}"
        fpcr = ["FPCR FRAME PASS Crypto.Kzg.FrPow.ARM64.FramedSchedule.preservesFPCR: [propext]",
                "FPCR FRAME PASS Crypto.Kzg.FrInverse.Qualified.ARM64.referenceWithFPCR: [propext]"]
        audit = "\n".join([*axioms, sail, *fpcr])
        kernels = "\n".join(f"{header}\nKERNEL PASS {claim}" for claim in claims)
        clean = {"axioms.log": audit, "kernel.log": kernels, "typed.log": "", "vectors.log": "",
                 "artifacts.json": '{"image":["linked"]}'}
        bad = [
            ("axioms.log", audit.replace(sail, ""), "Sail claim audit differs"),
            ("axioms.log", audit.replace(fpcr[0], ""), "requires both ARM64 FPCR frame audits"),
            ("axioms.log", audit.replace("Quot.sound", "unexpected"), "unapproved set"),
            ("kernel.log", kernels.replace(header, "reused", 1), "must contain one run for each ISA"),
            ("typed.log", "warning\n", "typed validation log differs"),
            ("vectors.log", "warning\n", "vectors validation log differs"),
            ("artifacts.json", '{"image":["different"]}', "artifact evidence differs"),
        ]
        with TemporaryDirectory() as directory:
            output = Path(directory)
            for name, content in clean.items():
                (output / f"{proof.name}-{name}").write_text(content)
            with patch("hmac_equal.commit", return_value="candidate"), patch("hmac_equal.source_hashes", return_value={}):
                self.assertEqual(evidence(ROOT, output, output, proof)["artifacts"], {"image": ["linked"]})
            for name, content, error in bad:
                with self.subTest(error=error):
                    path = output / f"{proof.name}-{name}"
                    path.write_text(content)
                    with self.assertRaisesRegex(ValueError, error):
                        evidence(ROOT, output, output, proof)
                    path.write_text(clean[name])

    def test_fresh_replay_dispatches_qualified_and_existing_modules(self):
        for selection, modules in (
            (KZG_FR_INVERSE, ("ARMQualified", "X86Qualified", "RISCVQualified")),
            (KZG_FR_POW, ("ARMQualified", "X86Equal", "RISCVEqual")),
            (KZG_FR_CANONICAL, ("ARMEqual", "X86Equal", "RISCVEqual")),
        ):
            with self.subTest(proof=selection.name):
                proof = replace(selection, check_artifacts=lambda *_: {})
                support = {"fresh": True}
                stem = "KzgFrCanonical" if selection is KZG_FR_CANONICAL else proof.module
                expected = [
                    [f"Proofs.{stem}.{module}", next(name for name in proof.theorems
                                                           if isa in name.split("."))]
                    for isa, module in zip(("ARM64", "X86_64", "RISCV64"), modules, strict=True)
                ]

                def simulate(command, **kwargs):
                    if "--run" in command:
                        module = ROOT / "lean" / (command[-2].replace(".", "/") + ".lean")
                        self.assertTrue(module.is_file(), module)
                    elif isinstance(command[-1], Path):
                        self.assertTrue(command[-1].is_file(), command[-1])
                    return CompletedProcess(command, 0, stdout=str(command[-1]) + "\n")

                def inspect(_root, _build, output, _proof):
                    actual = (output / f"{proof.name}-kernel.log").read_text().splitlines()
                    self.assertEqual(actual, [claim for _, claim in expected])
                    return support

                for jobs in ("1", "3"):
                    with patch.dict(os.environ, KZG_REPLAY_JOBS=jobs), \
                            patch("hmac_equal.subprocess.run", side_effect=simulate) as run, \
                            patch("hmac_equal.evidence", side_effect=inspect):
                        fresh_kzg_scalar_replay(ROOT, ROOT / "build", expected_statement(proof), support, proof)
                    replays = [invocation.args[0][-2:] for invocation in run.call_args_list
                               if "--run" in invocation.args[0]]
                    self.assertCountEqual(replays, expected)

    def test_artifact_checker_reads_the_supplied_candidate_models(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            # The script checkout is separate. Only the supplied candidate has
            # the synthetic model files with the exact presumed linked bytes.
            for module, contents in ((linked.pow_check.IMAGE, "linked power"),
                                     (linked.fr.IMAGE, "linked multiply"),
                                     (linked.IMAGE, "linked inverse")):
                path = root / module
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(contents)
            with (patch.object(linked.pow_check, "verify", return_value=({}, {}, {})),
                  patch.object(linked.pow_check, "image_source", return_value="linked power"),
                  patch.object(linked.fr, "image_source", return_value="linked multiply"),
                  patch.object(linked, "image_source", return_value="linked inverse")):
                self.assertEqual(linked.check(root / "build", "llvm-nm", root), {})
                (root / linked.pow_check.IMAGE).write_text("different power")
                with self.assertRaisesRegex(ValueError, "qualified Pow image changed"):
                    linked.check(root / "build", "llvm-nm", root)

    def test_only_the_leaf_with_all_native_results_gets_a_tick(self):
        with TemporaryDirectory() as directory:
            results = Path(directory)
            for target in KZG_FR_INVERSE.claims:
                (results / f"results-{target}.txt").write_text(f"FUNCTION {CALLER} PASS\n")
            claims = {target: set(entry["theorems"]) for target, entry in KZG_FR_INVERSE.claims.items()}
            graphs = {isa: {LEAF: {CALLER}, SIBLING: {CALLER}} for isa, _ in ISAS}
            roles = {CALLER: "L2"}
            def row(symbol):
                return table(symbol, "L0", results, graphs, roles, kzg_fr_inverse_claims=claims)
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ | ✅ |", row(LEAF))
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ |  |", row(SIBLING))
            (results / "results-windows-arm64.txt").unlink()
            self.assertIn("| ARM64 | ✅ |  | ✅ |  |", row(LEAF))

    def test_digest_rejects_incomplete_results_tables(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            doc = root / KZG_FR_INVERSE.documentation
            doc.parent.mkdir(parents=True)
            text = (ROOT / KZG_FR_INVERSE.documentation).read_text()
            doc.write_text(text)
            original = source_digest(root, doc, KZG_FR_INVERSE)
            heading = f"### `{LEAF}`"
            doc.write_text(text.replace(heading, "### `missing`"))
            with self.assertRaisesRegex(ValueError, "unrecognized .* Results content"):
                source_digest(root, doc, KZG_FR_INVERSE)
            prefix, leaf_table = text.split(heading, 1)
            doc.write_text(prefix + heading + leaf_table.replace("| ARM64 | ✅ | ✅ | ✅ |  |",
                                                                  "| ARM64 | ✅ | ✅ | ✅ | ✅ |", 1))
            self.assertEqual(source_digest(root, doc, KZG_FR_INVERSE), original)


if __name__ == "__main__":
    unittest.main()
