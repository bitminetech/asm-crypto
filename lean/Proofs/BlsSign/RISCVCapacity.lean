import Proofs.BlsSign.RISCVTest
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

theorem ParsedFrame.shorter_iff (p : Entry l msg dst base a) (h : ParsedFrame l msg a s) :
    (capacity s).toNat < (needed s).toNat ↔ ¬l.fits := by
  have i := p.inputs
  have c := i.contents.saved i.room i.msgAway i.dstAway h.data.frame
  unfold capacity needed
  rw [h.message,h.work]
  exact shorter i.room.valid c.capacity c.needed

theorem ParsedFrame.gate (h : ParsedFrame l msg a s) :
    ParsedFrame l msg a (afterGate s) := by
  refine ⟨h.data,?_,?_,?_,?_,?_,?_⟩
  · simpa (config := {decide := true}) [afterGate,CPU.reg,CPU.put] using h.stack
  · simpa (config := {decide := true}) [afterGate,CPU.reg,CPU.put] using h.message
  · simpa (config := {decide := true}) [afterGate,CPU.reg,CPU.put] using h.work
  · simpa (config := {decide := true}) [afterGate,CPU.reg,CPU.put] using h.signature
  · simpa (config := {decide := true}) [afterGate,CPU.reg,CPU.put] using h.gp
  · simpa (config := {decide := true}) [afterGate,CPU.reg,CPU.put] using h.tp

theorem Decided.at_gate (h : Decided l msg base a s) (ok : accepted (inputKey l a) = true) :
    s.pc = base + 46#64 := by rw [h.pc,ok];rfl

theorem Decided.small_pc (p : Entry l msg dst base a) (h : Decided l msg base a s)
    (ok : accepted (inputKey l a) = true) (small : ¬l.fits) :
    (afterGate s).pc = base + BitVec.ofNat 64 (Wrapper.reportOffset .short) := by
  simp only [afterGate,if_pos ((h.frame.shorter_iff p).mpr small),h.at_gate ok,BitVec.add_assoc]
  rfl

theorem Decided.next_pc (p : Entry l msg dst base a) (h : Decided l msg base a s)
    (ok : accepted (inputKey l a) = true) (fits : l.fits) :
    (afterGate s).pc = base + BitVec.ofNat 64 CallSite.point.start := by
  have enough := mt (h.frame.shorter_iff p).mp (not_not.mpr fits)
  simp only [afterGate,if_neg enough,h.at_gate ok,BitVec.add_assoc]
  rfl

#print axioms ParsedFrame.shorter_iff
#print axioms ParsedFrame.gate
#print axioms Decided.at_gate
#print axioms Decided.small_pc
#print axioms Decided.next_pc

end Crypto.BlsSign.RISCV64.Stages
