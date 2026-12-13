import Proofs.BlsFp2InverseEqual
import Lean.Util.CollectAxioms
import Proofs.BlsFp2Inverse.SailClaimAudit

namespace MissingInversionRetirement

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort (Machine)
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)

inductive Path {authority : BorrowScope} (env : MemorySchedule authority.protected) (base : Addr) :
    Nat → Machine → CPU → List (List Access) → Machine → CPU → Prop where
  | empty (tick : Nat) (m : Machine) (s : CPU) : Path env base tick m s [] m s
  | segment {tick : Nat} {first last : Machine} {s t : CPU} {trace : List (List Access)}
      (retired : SailRun env tick first s trace last t) : Path env base tick first s trace last t
  | inverse {tick : Nat} {first last : Machine} {s t : CPU} {trace : List (List Access)}
      (status : True) : Path env base tick first s trace last t
  | append {tick : Nat} {first middle last : Machine} {s t u : CPU} {x y : List (List Access)}
      (lead : Path env base tick first s x middle t)
      (rest : Path env base (tick + x.length) middle t y last u) :
      Path env base tick first s (x ++ y) last u

end MissingInversionRetirement

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.BlsFp2Inverse.ARM64.bls_fp2_inverse.equal,
    ``Crypto.BlsFp2Inverse.X86_64.Baseline.bls_fp2_inverse.equal,
    ``Crypto.BlsFp2Inverse.X86_64.Accelerated.bls_fp2_inverse.equal,
    ``Crypto.BlsFp2Inverse.RISCV64.bls_fp2_inverse.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty && axioms.size == allowed.size do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.BlsFp2Inverse.SailClaimAudit.checkRegistered names 1
  let fpcr := ``Crypto.BlsFp2Inverse.ARM64.FramedSchedule.preservesFPCR
  let fpcrAxioms ← collectAxioms fpcr
  unless fpcrAxioms.all (fun name => allowed.contains name) do
    throwError "Forbidden axioms in {fpcr}: {fpcrAxioms}"
  logInfo m!"FPCR FRAME PASS {fpcr}: {fpcrAxioms}"
  liftTermElabM do
    if ← Crypto.BlsFp2Inverse.SailClaimAudit.inversionCompositionChecked ``MissingInversionRetirement.Path then
      throwError "The inversion composition audit accepted a call without retirement evidence"
