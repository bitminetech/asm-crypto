import Proofs.BlsSign.RISCVResume

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.RISCV64.Stages

open Crypto.BlsSkToPk (accepted)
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


open EthLib.Cryptography.Bls (BlsError)
variable {err : BlsError}


def routed (s : CPU) := execute (rootCheck true) s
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

theorem Resumed.failure (h : Resumed l base a s) (p : Entry l msg dst base a)
    (ok : accepted (inputKey l a) = true) (fits : l.fits) (bad : BlsHashToG2Point.reference l.msg EthLib.Cryptography.Bls.Signatures.DST = .error err)
    (e : StatusRouted true s (routed s)) :
    (routed s).pc = base + 112#64 ∧ Outcome l a (failedRun s) := by
  obtain ⟨_,valid,_⟩ := accepted_scalar ok
  have code := worker_error h.answer bad
  refine ⟨?_,(e.leave h.exit).outcome ?_ p.aligned⟩
  · rw [e.pc,h.pc,code,BitVec.add_assoc];rfl
  · unfold Output
    rw [e.memory,e.regs]
    exact Answer.worker_failure p.inputs.room fits valid h.effect h.answer (by rw [code];decide)

theorem failure_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (ok : accepted (inputKey l a) = true) (ok' : accepted (inputKey l b) = true)
    (fits : l.fits) (bad : BlsHashToG2Point.reference l.msg EthLib.Cryptography.Bls.Signatures.DST = .error err)
    (stack : a.reg 2#5 = b.reg 2#5) (x : Resumed l base a s) (y : Resumed l base b t) :
    ∃ e, List.length e = 16 ∧ Replay base s e (failedRun s) ∧ Replay base t e (failedRun t) ∧
      Outcome l a (failedRun s) ∧ Outcome l b (failedRun t) := by
  have l₁ := status_replay (base := base) true s x.pc (p.image _ x.view) (p.code _ x.view)
  have l₂ := status_replay (base := base) true t y.pc (q.image _ y.view) (q.code _ y.view)
  have u := route_status true s
  have v := route_status true t
  obtain ⟨ps,i⟩ := x.failure p ok fits bad u
  obtain ⟨pt,j⟩ := y.failure q ok' fits bad v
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
#print axioms Resumed.failure
#print axioms failure_pair

end Crypto.BlsSign.RISCV64.Stages
