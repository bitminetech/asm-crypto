import Proofs.Secp256k1Sign.CandidateExecutions
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Secp256k1.Sign.ARM64.DrawStart.replay,
    ``Crypto.Secp256k1.Sign.ARM64.DrawStart.same_stage,
    ``Crypto.Secp256k1.Sign.ARM64.DrawStart.effect,
    ``Crypto.Secp256k1.Sign.ARM64.DrawStart.update,
    ``Crypto.Secp256k1.Sign.ARM64.DrawStart.retained,
    ``Crypto.Secp256k1.Sign.ARM64.DrawStart.multiply,
    ``Crypto.Secp256k1.Sign.ARM64.DrawStart.begin_calc,
    ``Crypto.Secp256k1.Sign.ARM64.Begun.choose,
    ``Crypto.Secp256k1.Sign.ARM64.CandidatePath.result,
    ``Crypto.Secp256k1.Sign.ARM64.DrawStart.candidates,
    ``Crypto.Secp256k1.Sign.ARM64.DrawStart.paired,
    ``Crypto.Secp256k1.Sign.ARM64.DrawPath.result,
    ``Crypto.Secp256k1.Sign.X86_64.DrawStart.replay,
    ``Crypto.Secp256k1.Sign.X86_64.DrawStart.same_stage,
    ``Crypto.Secp256k1.Sign.X86_64.DrawStart.effect,
    ``Crypto.Secp256k1.Sign.X86_64.DrawStart.update,
    ``Crypto.Secp256k1.Sign.X86_64.DrawStart.retained,
    ``Crypto.Secp256k1.Sign.X86_64.DrawStart.multiply,
    ``Crypto.Secp256k1.Sign.X86_64.DrawStart.begin_calc,
    ``Crypto.Secp256k1.Sign.X86_64.Begun.choose,
    ``Crypto.Secp256k1.Sign.X86_64.CandidatePath.result,
    ``Crypto.Secp256k1.Sign.X86_64.DrawStart.candidates,
    ``Crypto.Secp256k1.Sign.X86_64.DrawStart.paired,
    ``Crypto.Secp256k1.Sign.X86_64.DrawPath.result,
    ``Crypto.Secp256k1.Sign.RISCV64.DrawStart.replay,
    ``Crypto.Secp256k1.Sign.RISCV64.DrawStart.same_stage,
    ``Crypto.Secp256k1.Sign.RISCV64.DrawStart.effect,
    ``Crypto.Secp256k1.Sign.RISCV64.DrawStart.update,
    ``Crypto.Secp256k1.Sign.RISCV64.DrawStart.retained,
    ``Crypto.Secp256k1.Sign.RISCV64.DrawStart.multiply,
    ``Crypto.Secp256k1.Sign.RISCV64.DrawStart.begin_calc,
    ``Crypto.Secp256k1.Sign.RISCV64.Begun.choose,
    ``Crypto.Secp256k1.Sign.RISCV64.CandidatePath.result,
    ``Crypto.Secp256k1.Sign.RISCV64.DrawStart.candidates,
    ``Crypto.Secp256k1.Sign.RISCV64.DrawStart.paired,
    ``Crypto.Secp256k1.Sign.RISCV64.DrawPath.result,
    ``Crypto.Secp256k1.Sign.ARM64.DrawStart.ready]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
