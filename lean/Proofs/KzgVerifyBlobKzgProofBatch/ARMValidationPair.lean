import Proofs.KzgVerifyBlobKzgProofBatch.ARMValidationSupport

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation
open Crypto.Baseline (Region Address Authority)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 (State)
open Loops (Guard test back testState backState Back)
open Calculate (RowTrace Body)
open Reject (Gate Exit next out)


variable {ctx : Context} {v : Input} {w : Buffers} {i : Nat} {entry other s t u z : State}
    {link : Address}


theorem Support.walk (h : Support link ctx v w entry) (g : Support link ctx v w other)
    (left : Reached ctx v w entry i s) (right : Reached ctx v w other i t)
    (fuel : Nat) (enough : v.blobs.size - i ≤ fuel) :
    ∃ trace u z k, Run ctx v w i s trace u k ∧ Run ctx v w i t trace z k := by
  induction fuel generalizing i s t with
  | zero =>
    have done : v.blobs.size ≤ i := by omega
    have trace := guard_same (h.guard left) (g.guard right) ((h.stack left).trans (g.stack right).symm)
    refine ⟨_,_,testState t,none,.stop done (h.guard left),?_⟩
    rw [trace]
    exact .stop done (g.guard right)
  | succ n ih =>
    have trace := guard_same (h.guard left) (g.guard right) ((h.stack left).trans (g.stack right).symm)
    by_cases lt : i < v.blobs.size
    case neg =>
      refine ⟨_,_,testState t,none,.stop (Nat.le_of_not_lt lt) (h.guard left),?_⟩
      rw [trace]
      exact .stop (Nat.le_of_not_lt lt) (g.guard right)
    obtain ⟨row,u,z,check,one,two,same⟩ := h.progress g left right lt
    have stack := (h.returned left one).trans (g.returned right two).symm
    by_cases ok : u.readReg64 .x0 = 0
    · have ok' := same.symm.trans ok
      have phase := one.body.checked.2.1 ok
      subst check
      have a := h.success left one ok
      have b := g.success right two ok'
      have gate := gateTrace a.gate b.gate stack
      have jump := jump_same a.jump b.jump stack
      obtain ⟨tail,out,final,k,ls,rs⟩ :=
        ih (.step left one ok a) (.step right two ok' b) (by omega)
      refine ⟨_,out,final,k,.more one ok a.gate a.jump ls,?_⟩
      rw [trace,gate,jump]
      exact .more two ok' b.gate b.jump rs
    · have bad : z.readReg64 .x0 ≠ 0 := fun eq => ok (same.trans eq)
      have a := h.failure left one ok
      have b := g.failure right two bad
      have raw := one.body.status (one.valid.blob lt) ok
      have raw' := two.body.status (two.valid.blob lt) bad
      have log := Reject.same_trace check u z (a.pc.trans b.pc.symm) stack raw raw' a.stack b.stack
        ((h.linkSlot left one ok).trans (g.linkSlot right two bad).symm)
      refine ⟨_,_,out check z,some check,.fail one ok a,?_⟩
      rw [trace,log]
      exact .fail two bad b

theorem Support.pair (h : Support link ctx v w entry) (g : Support link ctx v w other) :
    ∃ trace u z k, Run ctx v w 0 entry trace u k ∧ Run ctx v w 0 other trace z k ∧
      Result ctx v w u k ∧ Result ctx v w z k := by
  obtain ⟨trace,u,z,k,left,right⟩ := h.walk g .first .first v.blobs.size (by omega)
  exact ⟨trace,u,z,k,left,right,left.from_start h.valid,right.from_start g.valid⟩

#print axioms Support.walk
#print axioms Support.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation
