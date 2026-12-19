import Proofs.Secp256k1Sign.PointLaunch
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Secp256k1.Sign.Within.away,
    ``Crypto.Secp256k1.Sign.Space.work_eq,
    ``Crypto.Secp256k1.Sign.Space.mac,
    ``Crypto.Secp256k1.Sign.Space.slot,
    ``Crypto.Secp256k1.Sign.Space.slot_align,
    ``Crypto.Secp256k1.Sign.Space.slots,
    ``Crypto.Secp256k1.Sign.Space.stack,
    ``Crypto.Secp256k1.Sign.Space.stack_slot,
    ``Crypto.Secp256k1.Sign.Space.return_slot,
    ``Crypto.Secp256k1.Sign.Space.slot_not_outside,
    ``Crypto.Secp256k1.Sign.Space.table,
    ``Crypto.Secp256k1.Sign.NativeWindow.keep,
    ``Crypto.Secp256k1.Sign.NativeWindow.permit,
    ``Crypto.Secp256k1.Sign.AuthorityWindow.permit,
    ``Crypto.Secp256k1.Sign.Space.aligned_stack,
    ``Crypto.Secp256k1.Sign.Space.child_stack,
    ``Crypto.Secp256k1.Sign.Space.link_slot,
    ``Crypto.Secp256k1.Sign.Space.stack_zero,
    ``Crypto.Secp256k1.Sign.ARM64.PointAccess.setup,
    ``Crypto.Secp256k1.Sign.ARM64.PointAccess.site_pc,
    ``Crypto.Secp256k1.Sign.ARM64.PointAccess.called,
    ``Crypto.Secp256k1.Sign.ARM64.point_replay,
    ``Crypto.Secp256k1.Sign.ARM64.point_public,
    ``Crypto.Secp256k1.Sign.X86_64.PointAccess.setup,
    ``Crypto.Secp256k1.Sign.X86_64.PointAccess.site_pc,
    ``Crypto.Secp256k1.Sign.X86_64.PointAccess.called,
    ``Crypto.Secp256k1.Sign.X86_64.point_replay,
    ``Crypto.Secp256k1.Sign.X86_64.point_public,
    ``Crypto.Secp256k1.Sign.RISCV64.PointAccess.setup,
    ``Crypto.Secp256k1.Sign.RISCV64.PointAccess.site_pc,
    ``Crypto.Secp256k1.Sign.RISCV64.PointAccess.called,
    ``Crypto.Secp256k1.Sign.RISCV64.point_replay,
    ``Crypto.Secp256k1.Sign.RISCV64.point_public,
    ``Crypto.Secp256k1.Sign.X86_64.PointAccess.dst]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
