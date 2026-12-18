import Proofs.BlsHashToG2.RISCVMaterials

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



theorem Entry.call_position (p : Entry l msg dst base a) (fits : l.fits) :
    (gateEnd a).pc = base + BitVec.ofNat 64 CallSite.point.start := by
  rw [gateEnd,p.inputs.accept (Stages.saved a) fits,p.pc]
  rfl

theorem Entry.launch (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (fits : l.fits) (stack : (a.reg 2) = (b.reg 2)) :
    ∃ e, List.length e ≤ 31 ∧ Replay base a e (entered .point base (gateEnd a)) ∧
      Replay base b e (entered .point base (gateEnd b)) := by
  obtain ⟨e,len,left,right⟩ := p.front_pair q stack
  have ps := p.call_position fits
  have pt := q.call_position fits

  obtain ⟨f,n,s,t⟩ := invoke_paired .point (gateEnd a) (gateEnd b) ps pt
    (p.image _ p.gated) (q.image _ q.gated) (p.code _ p.gated) (q.code _ q.gated)
  exact ⟨e++f,by rw [List.length_append,len];omega,left.append s,right.append t⟩

#print axioms Entry.call_position
#print axioms Entry.launch

end Crypto.BlsHashToG2.RISCV64.Stages
