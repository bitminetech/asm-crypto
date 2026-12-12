#!/usr/bin/env python3
"""Check domain image mutations and that the receipt applies only to its leaf."""

import json
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_kzg_domain_linked_images as binder
from hmac_equal import KZG_DOMAIN, expected_statement, validate_domain_requirements
from tick_tables import ISAS, table

ROOT = Path(__file__).resolve().parents[2]
CALLER = "crypto_kzg_recover_cells_and_kzg_proofs"


class KzgDomainRegistrationTests(unittest.TestCase):
    def test_claim_matches_scope_and_docs(self):
        validate_domain_requirements(ROOT, KZG_DOMAIN)
        scope = json.loads((ROOT / "lean/verification-scope.json").read_text())["kzg_domain_equal"]
        self.assertEqual(len(scope["targets"]), 13)
        for target in scope["targets"].values():
            self.assertEqual(target["entries"], [binder.SYMBOL])
            self.assertTrue((ROOT / target["statement_modules"][binder.SYMBOL]).is_file())
        statement = expected_statement(KZG_DOMAIN)
        for fragment in ("rootsOfUnityBrp 4096", ".baseline", ".sha", "out.reg 10#5 = 0"):
            self.assertIn(fragment, statement)

    def test_image_mutations_fail(self):
        text = (ROOT / binder.IMAGE).read_text()
        models = {}
        for isa in ("arm64", "x86_64", "x86_64-sha", "riscv64"):
            prefix = binder.LAYOUT[isa.removesuffix("-sha")][0] + ("Sha" if isa.endswith("-sha") else "")
            def value(name):
                return int(re.search(rf"def {prefix}{name} : Int := (-?\d+)", text)[1])
            def instructions(name):
                return re.search(rf"def {prefix}{name} : .*? := (.*?)(?=\ndef |\n\n)", text, re.S)[1]
            def array_literals(source):
                return [bytes.fromhex("".join(re.findall(r"0x([0-9a-f]{2})", item)))
                        for item in re.findall(r"#\[([^]]+)\]", source)]
            suffix = array_literals(instructions("FetchSuffix"))[0] if isa == "riscv64" else b""
            pools = tuple(value(name) for name in ("RootsOrderDelta", "ReversalOrderDelta", "ReversalStrideDelta"))
            models[isa] = (array_literals(instructions("Instructions")), value("RootsDelta"),
                           value("ReversalDelta"), pools, suffix)
        self.assertEqual(binder.image_source(models), text)

        for description, target, index, transform in (
            ("root call displacement", "arm64", 1, lambda n: n + 4),
            ("SHA reverse call displacement", "x86_64-sha", 2, lambda n: n + 1),
            ("reversal stride buffer", "x86_64", 3, lambda offsets: (*offsets[:2], offsets[2] + 8)),
            ("RV64 return suffix", "riscv64", 4, lambda suffix: bytes([suffix[0] ^ 1, suffix[1]])),
        ):
            with self.subTest(description=description):
                altered = models.copy()
                fields = list(altered[target])
                fields[index] = transform(fields[index])
                altered[target] = tuple(fields)
                with patch.object(binder, "verify", return_value=({}, altered)):
                    with self.assertRaisesRegex(ValueError, "domain executable image differs"):
                        binder.check(ROOT / "build", "llvm-nm", ROOT)

    def test_functional_status_and_pins_are_bound_to_the_domain(self):
        workflow = (ROOT / ".github/workflows/ci.yml").read_text()
        job = workflow.split("  kzg-domain-proofs:\n", 1)[1].split("\n  kzg-bit-reversal-proofs:", 1)[0]
        self.assertIn("tests/runner/check_kzg_domain_supporting_proofs.sh vectors", job)
        self.assertIn("hmac_equal.py check --kzg-domain", job)
        runner = (ROOT / "tests/runner/check_kzg_domain_supporting_proofs.sh").read_text()
        self.assertIn("test_kzg_domain_native.py", runner)
        self.assertIn("replay_audited_proofs.py Proofs.KzgDomain", runner)
        self.assertIn("--kzg-domain-equal-receipt proof-downloads/kzg-domain-proof-checks/", workflow)
        pinned = (ROOT / ".github/workflows/arm64-equal-pin.yml").read_text()
        self.assertIn("hmac_equal.py verify --kzg-domain", pinned)
        self.assertIn("name: kzg-domain-equal-checked", pinned)

    def test_only_the_domain_receives_a_tick(self):
        sibling = "crypto_kzg_bit_reversal"
        with TemporaryDirectory() as directory:
            results = Path(directory)
            for target in KZG_DOMAIN.claims:
                (results / f"results-{target}.txt").write_text(f"FUNCTION {CALLER} PASS\n")
            claims = {target: set(entry["theorems"]) for target, entry in KZG_DOMAIN.claims.items()}
            graphs = {isa: {binder.SYMBOL: {CALLER}, sibling: {CALLER}} for isa, _ in ISAS}
            roles = {CALLER: "L2"}
            def row(symbol):
                return table(symbol, "L0", results, graphs, roles, kzg_domain_claims=claims)
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ | ✅ |", row(binder.SYMBOL))
            self.assertIn("| ARM64 | ✅ | ✅ | ✅ |  |", row(sibling))
            (results / "results-windows-arm64.txt").unlink()
            self.assertIn("| ARM64 | ✅ |  | ✅ |  |", row(binder.SYMBOL))


if __name__ == "__main__":
    unittest.main()
