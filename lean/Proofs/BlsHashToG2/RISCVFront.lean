import Proofs.BlsHashToG2.RISCVEntry

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2.RISCV64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (CodeGrants savedOffset reservedStack)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child l.dst}
  {base : Address} {a b s t : CPU} {fast : Bool}


theorem saved (a : CPU) : Captured a (start a) := capture_effect a

theorem Entry.front_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (stack : a.reg 2#5 = b.reg 2#5) :
    ∃ e, List.length e = 25 ∧ Replay base a e (gateEnd a) ∧ Replay base b e (gateEnd b) := by
  obtain ⟨e,len,left,right⟩ := Wrapper.capture_paired a b p.pc q.pc stack
    (p.image _ (.refl _)) (q.image _ (.refl _)) (p.code _ (.refl _)) (q.code _ (.refl _)) p.save q.save
  have capA := Stages.saved a
  have capB := Stages.saved b
  have ps : (start a).pc = base+36#64 := by rw [capA.pc,p.pc]
  have pt : (start b).pc = base+36#64 := by rw [capB.pc,q.pc]
  obtain ⟨f,size,s,t⟩ := Wrapper.gate_pair ps pt (p.image _ p.saved) (q.image _ q.saved)
    (p.code _ p.saved) (q.code _ q.saved) (p.header capA) (q.header capB)
    (by rw [capA.savedMsg,capB.savedMsg,p.inputs.message,q.inputs.message])
    (by rw [capA.savedDst,capB.savedDst,p.inputs.domain,q.inputs.domain])
    (by rw [capA.work,capB.work,p.inputs.work,q.inputs.work])
  exact ⟨e ++ f,by rw [List.length_append,len,size],left.append s,right.append t⟩

#print axioms saved
#print axioms Entry.front_pair

end Crypto.BlsHashToG2.RISCV64.Stages
