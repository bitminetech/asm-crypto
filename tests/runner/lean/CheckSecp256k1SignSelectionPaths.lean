import Proofs.Secp256k1Sign.SelectionPaths
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Secp256k1.Sign.SlotsAt.initial,
    ``Crypto.Secp256k1.Sign.same_limbs,
    ``Crypto.Secp256k1.Sign.SlotsAt.keep,
    ``Crypto.Secp256k1.Sign.Copy.pair,
    ``Crypto.Secp256k1.Sign.merge_packed,
    ``Crypto.Secp256k1.Sign.ARM64.pack_effect,
    ``Crypto.Secp256k1.Sign.ARM64.selection_effect,
    ``Crypto.Secp256k1.Sign.ARM64.Packed.selection,
    ``Crypto.Secp256k1.Sign.ARM64.choice_replay,
    ``Crypto.Secp256k1.Sign.ARM64.choice_public,
    ``Crypto.Secp256k1.Sign.ARM64.commit_selection,
    ``Crypto.Secp256k1.Sign.ARM64.candidate_choice,
    ``Crypto.Secp256k1.Sign.X86_64.pack_effect,
    ``Crypto.Secp256k1.Sign.X86_64.selection_effect,
    ``Crypto.Secp256k1.Sign.X86_64.Packed.selection,
    ``Crypto.Secp256k1.Sign.X86_64.choice_replay,
    ``Crypto.Secp256k1.Sign.X86_64.choice_public,
    ``Crypto.Secp256k1.Sign.X86_64.commit_selection,
    ``Crypto.Secp256k1.Sign.X86_64.candidate_choice,
    ``Crypto.Secp256k1.Sign.RISCV64.pack_effect,
    ``Crypto.Secp256k1.Sign.RISCV64.selection_effect,
    ``Crypto.Secp256k1.Sign.RISCV64.Packed.selection,
    ``Crypto.Secp256k1.Sign.RISCV64.choice_replay,
    ``Crypto.Secp256k1.Sign.RISCV64.choice_public,
    ``Crypto.Secp256k1.Sign.RISCV64.commit_selection,
    ``Crypto.Secp256k1.Sign.RISCV64.candidate_choice,
    ``Crypto.Secp256k1.Sign.ARM64.copy_start_effect,
    ``Crypto.Secp256k1.Sign.ARM64.copy_start_checked,
    ``Crypto.Secp256k1.Sign.ARM64.copy_start_replay,
    ``Crypto.Secp256k1.Sign.ARM64.copy_start_public,
    ``Crypto.Secp256k1.Sign.ARM64.candidate_copy,
    ``Crypto.Secp256k1.Sign.X86_64.copy_start_effect,
    ``Crypto.Secp256k1.Sign.X86_64.copy_start_checked,
    ``Crypto.Secp256k1.Sign.X86_64.copy_start_replay,
    ``Crypto.Secp256k1.Sign.X86_64.copy_start_public,
    ``Crypto.Secp256k1.Sign.X86_64.candidate_copy,
    ``Crypto.Secp256k1.Sign.RISCV64.fetch_wide,
    ``Crypto.Secp256k1.Sign.RISCV64.residue_replay,
    ``Crypto.Secp256k1.Sign.RISCV64.residue_grants,
    ``Crypto.Secp256k1.Sign.X86_64.pack_grants,
    ``Crypto.Secp256k1.Sign.RISCV64.pack_grants]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
