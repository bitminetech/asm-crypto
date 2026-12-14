import Proofs.BlsFp2SqrtEqual
import Proofs.BlsFp2Sqrt.SailClaimAudit
import Lean.Util.CollectAxioms

namespace UnlinkedFp2SqrtRetirement

open Crypto.Baseline
open Crypto.RISCV64 (Addr Access CPU MemorySchedule)
open Crypto.RISCV64.SailPort (Machine)
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)

inductive Path {authority : BorrowScope} (env : MemorySchedule authority.protected) (base : Addr) :
    Nat → Machine → CPU → List (List Access) → Machine → CPU → Prop where
  | nil (tick : Nat) (m : Machine) (s : CPU) : Path env base tick m s [] m s
  | segment {tick : Nat} {first last : Machine} {s t : CPU} {trace : List (List Access)}
      (retired : SailRun env tick first s trace last t) : Path env base tick first s trace last t
  | power {tick : Nat} {first last : Machine} {s t : CPU} {trace : List (List Access)}
      (retired : Crypto.BlsFpPow.RISCV64.Standard.SailPath env tick first s trace last t) : Path env base tick first s trace last t
  | inverse (unlinkedBase : Addr) {tick : Nat} {first last : Machine} {s t : CPU} {trace : List (List Access)}
      (retired : Crypto.BlsFpInverse.RISCV64.Standard.EnclosingSail env unlinkedBase tick first s trace last t) :
      Path env base tick first s trace last t
  | append {tick : Nat} {first middle last : Machine} {s t u : CPU} {x y : List (List Access)}
      (head : Path env base tick first s x middle t)
      (tail : Path env base (tick + x.length) middle t y last u) : Path env base tick first s (x ++ y) last u

end UnlinkedFp2SqrtRetirement

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.BlsFp2Sqrt.ARM64.bls_fp2_sqrt.equal,
    ``Crypto.BlsFp2Sqrt.X86_64.Baseline.bls_fp2_sqrt.equal,
    ``Crypto.BlsFp2Sqrt.X86_64.Accelerated.bls_fp2_sqrt.equal,
    ``Crypto.BlsFp2Sqrt.RISCV64.bls_fp2_sqrt.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty && axioms.size == allowed.size do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.BlsFp2Sqrt.SailClaimAudit.checkRegistered names 1
  let fpcr := ``Crypto.BlsFp2Sqrt.ARM64.FramedSchedule.preservesFPCR
  let fpcrAxioms ← collectAxioms fpcr
  unless fpcrAxioms.all (fun name => allowed.contains name) do
    throwError "Forbidden axioms in {fpcr}: {fpcrAxioms}"
  logInfo m!"FPCR FRAME PASS {fpcr}: {fpcrAxioms}"
  liftTermElabM do
    if ← Crypto.BlsFp2Sqrt.SailClaimAudit.sqrtCompositionChecked ``UnlinkedFp2SqrtRetirement.Path then
      throwError "The Fp2 square root audit accepted retirement at an unrelated child base"
