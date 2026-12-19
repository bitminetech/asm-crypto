import Proofs.BlsSign.RISCVCapacity
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.RISCV64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (CodeGrants savedOffset reservedStack)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}
  {base : Address} {a b s t : CPU} {fast : Bool}


open Crypto.BlsHashToG2Point (savedAt)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.BlsSkToPk (accepted accepted_status)

theorem ParsedFrame.reported (h : ParsedFrame l msg a s) (r : Report) :
    ParsedFrame l msg a (report r s) := by
  refine ⟨h.data,?_,?_,?_,?_,?_,?_⟩
  · simpa (config := {decide := true}) [report,CPU.reg,CPU.put,CPU.advance] using h.stack
  · simpa (config := {decide := true}) [report,CPU.reg,CPU.put,CPU.advance] using h.message
  · simpa (config := {decide := true}) [report,CPU.reg,CPU.put,CPU.advance] using h.work
  · simpa (config := {decide := true}) [report,CPU.reg,CPU.put,CPU.advance] using h.signature
  · simpa (config := {decide := true}) [report,CPU.reg,CPU.put,CPU.advance] using h.gp
  · simpa (config := {decide := true}) [report,CPU.reg,CPU.put,CPU.advance] using h.tp

theorem Decided.short (p : Entry l msg dst base a) (h : Decided l msg base a s)
    (ok : accepted (inputKey l a) = true) (small : ¬l.fits) :
    Exit a (report .short (afterGate s)) ∧ Output l a (report .short (afterGate s)) := by
  have x := h.frame.gate.reported .short
  obtain ⟨k,valid,_⟩ := accepted_scalar ok
  refine ⟨x.exit p,?_⟩
  have code : (report .short (afterGate s)).reg 10#5 = 1#64 := by
    rw [report,Crypto.RISCV64.reg_put]
    rfl
  unfold Output
  rw [code]
  exact Answer.insufficient p.inputs.room x.data.frame valid small

#print axioms ParsedFrame.reported
#print axioms Decided.short

end Crypto.BlsSign.RISCV64.Stages
