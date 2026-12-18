import Proofs.BlsHashToG2.RISCVFront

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



def shortRun (a : CPU) := returned (report .short (gateEnd a))

theorem Entry.short_case (p : Entry l msg dst base a) (small : ¬ l.fits) :
    Outcome l a (shortRun a) := by
  obtain ⟨x,y⟩ := p.inputs.short (Stages.saved a) small
  exact x.outcome y p.aligned

theorem gate_stack (a : CPU) : (gateEnd a).reg 2#5 = a.reg 2 - 304#64 := by
  have stack (s : CPU) : (afterGate s).reg 2#5 = s.reg 2 := by
    simp (config := {decide := true}) [afterGate,CPU.reg,CPU.put]
  rw [gateEnd,stack,(saved a).stack]

theorem Entry.gate_read (p : Entry l msg dst base a) :
    ∀ slot ∈ frameSlots, (Access.read ((gateEnd a).reg 2#5 + savedOffset 192 slot) .double).permitted
      (gateEnd a).mem = true := by
  rw [gate_stack]
  exact fun slot hit => retained_access p.gated.access _ (p.restore slot hit)

theorem Entry.short_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (small : ¬l.fits) (stack : a.reg 2#5 = b.reg 2#5) :
    ∃ e, List.length e = 41 ∧ Replay base a e (shortRun a) ∧ Replay base b e (shortRun b) ∧
      Outcome l a (shortRun a) ∧ Outcome l b (shortRun b) := by
  obtain ⟨e,len,left,right⟩ := p.front_pair q stack
  have pc : (gateEnd a).pc = base + BitVec.ofNat 64 (Wrapper.reportOffset .short) := by
    rw [gateEnd,p.inputs.reject (Stages.saved a) small,p.pc];rfl
  have qc : (gateEnd b).pc = base + BitVec.ofNat 64 (Wrapper.reportOffset .short) := by
    rw [gateEnd,q.inputs.reject (Stages.saved b) small,q.pc];rfl
  have same : (gateEnd a).reg 2#5 = (gateEnd b).reg 2#5 := by
    change a.reg 2 = b.reg 2 at stack
    rw [gate_stack,gate_stack,stack]
  obtain ⟨f,n,s,t⟩ := report_return .short pc qc same (p.image _ p.gated) (q.image _ q.gated)
    (p.code _ p.gated) (q.code _ q.gated) p.gate_read q.gate_read
  exact ⟨e++f,by rw [List.length_append,len,n],left.append s,right.append t,p.short_case small,q.short_case small⟩

#print axioms Entry.short_case
#print axioms gate_stack
#print axioms Entry.gate_read
#print axioms Entry.short_pair

end Crypto.BlsHashToG2.RISCV64.Stages
