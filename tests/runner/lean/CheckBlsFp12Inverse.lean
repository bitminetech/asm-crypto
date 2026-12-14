import Proofs.BlsFp12InverseEqual
import Proofs.BlsFp12Inverse.SailClaimAudit
import Lean.Util.CollectAxioms

namespace UnlinkedFp12Retirement

open Crypto.Baseline
open Crypto.RISCV64 (Addr Access CPU MemorySchedule)
open Crypto.RISCV64.SailPort (Machine)
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)

inductive Path {authority : BorrowScope} (env : MemorySchedule authority.protected) (base : Addr) :
    Nat → Machine → CPU → List (List Access) → Machine → CPU → Prop where
  | nil (tick : Nat) (m : Machine) (s : CPU) : Path env base tick m s [] m s
  | segment {tick : Nat} {first last : Machine} {s t : CPU} {trace : List (List Access)}
      (retired : SailRun env tick first s trace last t) : Path env base tick first s trace last t
  | inverse {tick : Nat} {first last : Machine} {s t : CPU} {trace : List (List Access)}
      (retired : Crypto.BlsFp6Inverse.RISCV64.SailPath env (base + 2#64) tick first s trace last t) :
      Path env base tick first s trace last t
  | append {tick : Nat} {first middle last : Machine} {s t u : CPU} {x y : List (List Access)}
      (head : Path env base tick first s x middle t)
      (tail : Path env base (tick + x.length) middle t y last u) : Path env base tick first s (x ++ y) last u

end UnlinkedFp12Retirement

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.BlsFp12Inverse.ARM64.Ambient.bls_fp12_inverse.equal,
    ``Crypto.BlsFp12Inverse.X86_64.Ambient.bls_fp12_inverse.equal,
    ``Crypto.BlsFp12Inverse.X86_64.ADX.Ambient.bls_fp12_inverse.equal,
    ``Crypto.BlsFp12Inverse.RISCV64.Ambient.bls_fp12_inverse.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun name => !allowed.contains name
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.BlsFp12Inverse.SailClaimAudit.check names[3]!
  liftTermElabM do
    if ← Crypto.BlsFp12Inverse.SailClaimAudit.composed ``UnlinkedFp12Retirement.Path then
      throwError "The Fp12 inversion audit accepted retirement at an unrelated child base"
  let fpcr := ``Crypto.BlsFp12Inverse.ARM64.FramedSchedule.preservesFPCR
  let fpcrAxioms ← collectAxioms fpcr
  unless fpcrAxioms.all (fun name => allowed.contains name) do
    throwError "Forbidden axioms in {fpcr}: {fpcrAxioms}"
  logInfo m!"FPCR FRAME PASS {fpcr}: {fpcrAxioms}"
