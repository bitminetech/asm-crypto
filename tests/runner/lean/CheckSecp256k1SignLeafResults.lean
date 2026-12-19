import Proofs.Secp256k1Sign.LeafResults
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Secp256k1.Sign.ScalarGeometry.short,
    ``Crypto.Secp256k1.Sign.ScalarGeometry.order_separate,
    ``Crypto.Secp256k1.Sign.Space.link_separate,
    ``Crypto.Secp256k1.Sign.LeafData.lhs,
    ``Crypto.Secp256k1.Sign.LeafData.rhs,
    ``Crypto.Secp256k1.Sign.ARM64.AtScalar.field_right,
    ``Crypto.Secp256k1.Sign.ARM64.AtScalar.field_values,
    ``Crypto.Secp256k1.Sign.ARM64.AtScalar.field_bounds,
    ``Crypto.Secp256k1.Sign.ARM64.AtScalar.field_access,
    ``Crypto.Secp256k1.Sign.ARM64.AtScalar.evaluate,
    ``Crypto.Secp256k1.Sign.ARM64.AtScalar.produced,
    ``Crypto.Secp256k1.Sign.ARM64.ScalarAccess.field_step,
    ``Crypto.Secp256k1.Sign.X86_64.AtScalar.field_right,
    ``Crypto.Secp256k1.Sign.X86_64.AtScalar.field_values,
    ``Crypto.Secp256k1.Sign.X86_64.AtScalar.field_bounds,
    ``Crypto.Secp256k1.Sign.X86_64.AtScalar.field_access,
    ``Crypto.Secp256k1.Sign.X86_64.AtScalar.evaluate,
    ``Crypto.Secp256k1.Sign.X86_64.AtScalar.produced,
    ``Crypto.Secp256k1.Sign.X86_64.ScalarAccess.field_step,
    ``Crypto.Secp256k1.Sign.RISCV64.AtScalar.field_right,
    ``Crypto.Secp256k1.Sign.RISCV64.AtScalar.field_values,
    ``Crypto.Secp256k1.Sign.RISCV64.AtScalar.field_bounds,
    ``Crypto.Secp256k1.Sign.RISCV64.AtScalar.field_access,
    ``Crypto.Secp256k1.Sign.RISCV64.AtScalar.evaluate,
    ``Crypto.Secp256k1.Sign.RISCV64.AtScalar.produced,
    ``Crypto.Secp256k1.Sign.RISCV64.ScalarAccess.field_step,
    ``Crypto.Secp256k1.Sign.ARM64.cell_rights,
    ``Crypto.Secp256k1.Sign.X86_64.AtScalar.footprints,
    ``Crypto.Secp256k1.Sign.RISCV64.AtScalar.footprints,
    ``Crypto.Secp256k1.Sign.X86_64.AtScalar.scratch,
    ``Crypto.Secp256k1.Sign.RISCV64.AtScalar.scratch]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
