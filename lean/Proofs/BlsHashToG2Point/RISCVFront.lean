import Proofs.BlsHashToG2Point.RISCVInitial

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.RISCV64.Stages

open Crypto.Baseline
open Crypto.RISCV64 (CPU Access)
open Crypto.HMACSHA256 (stackRegion)

open Crypto.BlsXmd.RISCV64 (Context domainRegion)
open Crypto.BlsXmd.ARM64 (Holds)
open EthLib.Cryptography.Bls.HashToCurve (oversizeDstPrefix)
open Crypto.Poly1305.RISCV64 (reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {base top : BitVec 64} {sc : BorrowScope} {c : Context} {g : Grant l c top}
  {msg : Input l l.msg} {dst : Input l l.dst} {a b s t u v : CPU} {e f : List (List Access)}

theorem Initial.capture (_p : Initial base sc g msg dst a) : Captured a (Crypto.BlsFp2Sgn0.RISCV64.execute capture a) := by
  exact capture_effect a

theorem capture_pair (p : Initial base sc g msg dst a) (q : Initial base sc g msg dst b) :
    ∃ e, List.length e = 16 ∧ Path l base top sc a e (Crypto.BlsFp2Sgn0.RISCV64.execute capture a) ∧ Path l base top sc b e (Crypto.BlsFp2Sgn0.RISCV64.execute capture b) := by
  have same : a.reg 2 = b.reg 2 := by
    have h := p.topEq.symm.trans q.topEq
    unfold savedAt at h
    simpa only [BitVec.sub_add_cancel] using congrArg (· + BitVec.ofNat 64 112) h
  have x := p.ready (.start _)
  have y := q.ready (.start _)

  obtain ⟨ev,n,left,right⟩ := Wrapper.capture_paired a b p.pc q.pc same
    x.loaded y.loaded x.code y.code p.save q.save
  exact ⟨ev,n,.wrapper x left,.wrapper y right⟩

theorem Initial.header_path (p : Initial base sc g msg dst a) (h : Captured a s) :
    Path l base top sc s (headerEvents s) (headerState s) := by
  have pc : s.pc = base + 32#64 := by rw [h.pc,p.pc]
  have f := saved_frame p.inputs.room h
  have ready := p.ready f
  apply Path.wrapper ready

  exact Wrapper.header_linked s pc ready.loaded ready.code (p.header h).grants

theorem Initial.atTop (p : Initial base sc g msg dst a) (h : Captured a s) : s.reg 2 = top :=
  h.stack.trans p.topEq.symm

theorem Initial.here (p : Initial base sc g msg dst a) (h : Captured a s) : s.pc = base + 32#64 :=
  h.pc.trans (congrArg (· + _) p.pc)

theorem header_pair (p : Initial base sc g msg dst a) (q : Initial base sc g msg dst b) (x : Captured a s) (y : Captured b t) :
    ∃ e, List.length e = 11 ∧ Path l base top sc s e (headerState s) ∧ Path l base top sc t e (headerState t) := by
  have left := p.header_path x
  have right := q.header_path y
  have pc := (p.here x).trans (q.here y).symm
  have work := (x.work.trans p.inputs.work).trans (y.work.trans q.inputs.work).symm
  have ma := (x.msg.trans p.inputs.message).trans (y.msg.trans q.inputs.message).symm
  have mb := (x.dst.trans p.inputs.domain).trans (y.dst.trans q.inputs.domain).symm
  change s.reg 19#5 = t.reg 19#5 at work
  change s.reg 10#5 = t.reg 10#5 at ma
  change s.reg 11#5 = t.reg 11#5 at mb
  have same : headerEvents s = headerEvents t := by
    simp only [headerEvents,pc,work,ma,mb]
  refine ⟨_,rfl,left,?_⟩
  rw [same]
  exact right

#print axioms Initial.capture
#print axioms capture_pair
#print axioms Initial.header_path
#print axioms Initial.atTop
#print axioms Initial.here
#print axioms header_pair

end Crypto.BlsHashToG2Point.RISCV64.Stages
