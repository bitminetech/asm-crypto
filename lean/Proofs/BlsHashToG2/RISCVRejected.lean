import Proofs.BlsHashToG2.RISCVResume
import Proofs.BlsHashToG2.RISCVScanReplay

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


open EthLib.Cryptography.Bls (BlsError)
variable {err : BlsError}


def routed (s : CPU) := execute (rootCheck false) s
def failedRun (s : CPU) := returned (routed s)

theorem StatusRouted.leave {second : Bool} (e : StatusRouted second s t) (x : Exit a s) :
    Exit a t := by
  refine ⟨x.valid,?_,?_,?_,?_⟩
  · rw [e.regs,x.stack]
  · rw [e.memory];exact x.saved
  · rw [e.regs,x.gp]
  · rw [e.regs,x.tp]

theorem StatusRouted.view {second : Bool} (e : StatusRouted second s t) (x : View l a s) : View l a t := by
  constructor <;> rw [e.memory]
  · exact x.access
  · exact x.fixed

theorem Entry.restore_read (p : Entry l msg dst base a) (x : Exit a s) (v : View l a s) :
    ∀ slot ∈ frameSlots, (Access.read (s.reg 2#5 + savedOffset 192 slot) .double).permitted s.mem = true := by
  rw [x.stack]
  exact fun slot hit => retained_access v.access _ (p.restore slot hit)

theorem Resumed.failure (h : Resumed l base a s) (p : Entry l msg dst base a)
    (fits : l.fits) (bad : BlsHashToG2Point.reference l.msg l.dst = .error err)
    (e : StatusRouted false s (routed s)) :
    (routed s).pc = base + 156#64 ∧ Outcome l a (failedRun s) := by
  have code := worker_error h.answer bad
  refine ⟨?_,(e.leave h.exit).outcome ?_ p.aligned⟩
  · rw [e.pc,h.pc,show checkedReg false = 10#5 from rfl,code,BitVec.add_assoc];rfl
  · unfold Output
    rw [e.memory,e.regs]
    exact Answer.worker_failure p.inputs.room fits h.effect h.answer (by rw [code];decide)

theorem failure_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (fits : l.fits) (bad : BlsHashToG2Point.reference l.msg l.dst = .error err)
    (stack : a.reg 2#5 = b.reg 2#5) (x : Resumed l base a s) (y : Resumed l base b t) :
    ∃ e, List.length e = 16 ∧ Replay base s e (failedRun s) ∧ Replay base t e (failedRun t) ∧
      Outcome l a (failedRun s) ∧ Outcome l b (failedRun t) := by
  have l₁ := status_replay (base := base) false s x.pc (p.image _ x.view) (p.code _ x.view)
  have l₂ := status_replay (base := base) false t y.pc (q.image _ y.view) (q.code _ y.view)
  have u := route_status false s
  have v := route_status false t
  obtain ⟨ps,i⟩ := x.failure p fits bad u
  obtain ⟨pt,j⟩ := y.failure q fits bad v
  have xs := u.leave x.exit
  have xt := v.leave y.exit
  have a₁ := u.view x.view
  have b₁ := v.view y.view
  obtain ⟨f,n,r₁,r₂⟩ := Wrapper.finish_paired .ok (base := base) _ _ ps pt
    (by rw [routed,routed,xs.stack,xt.stack,stack]) (p.image _ a₁) (q.image _ b₁)
    (p.code _ a₁) (q.code _ b₁) (p.restore_read xs a₁) (q.restore_read xt b₁)
  refine ⟨_,?_,l₁.append r₁,l₂.append r₂,i,j⟩
  rw [List.length_append,n];rfl

#print axioms StatusRouted.leave
#print axioms StatusRouted.view
#print axioms Entry.restore_read
#print axioms Resumed.failure
#print axioms failure_pair

end Crypto.BlsHashToG2.RISCV64.Stages
