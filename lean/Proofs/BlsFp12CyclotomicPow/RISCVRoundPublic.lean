import Proofs.BlsFp12CyclotomicPow.RISCVRounds
set_option autoImplicit false
set_option maxRecDepth 15000

namespace Crypto.BlsFp12CyclotomicPow.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFp12Mul (values fromFp12)
open Crypto.BlsFp12CyclotomicSquare (InSubgroup)

def productBound := 4 + Child.multiply.limit + 1 + 435
def roundBound := (4 + Child.square.limit) + (3 + (productBound + 2))

theorem paired_bit {x y : Addr} (a : Invocation x) (b : Invocation y) (same : SamePublic a.cpu b.cpu)
    {s t : CPU} {i : Fin 64} (hl : Tested a.cpu s i) (hr : Tested b.cpu t i) :
    ∃ u v events, events.length ≤ productBound ∧ Path a.cpu s events u ∧
      Path b.cpu t events v ∧ Next a.cpu u i ∧ Next b.cpu v i := by
  have eq := congrArg (fun v : Addr => v.getLsbD i.val) same.exponentValue
  cases bit : (exponent a.cpu).getLsbD i.val with
  | false =>
    obtain ⟨u,lp,l⟩ := tested_copy a hl bit
    obtain ⟨v,rp,r⟩ := tested_copy b hr (eq.symm.trans bit)
    have pc : s.pc = t.pc := by rw [hl.pc,hr.pc,same.pc,same.exponentValue]
    have eq' : backTrace s = backTrace t := back_public same pc hl.state hr.state
    rw [← eq'] at rp
    refine ⟨_,_,_,?_,lp,rp,l,r⟩
    rw [backTrace,List.length_append,observations_length,loopObservations_length]
    exact Nat.le_add_left 435 _
  | true =>
    have bit' := eq.symm.trans bit
    obtain ⟨u,v,e,bound,lp,rp,l,r⟩ := call_pair a b same (hl.mul bit) (hr.mul bit')
    obtain ⟨_,lu,lh⟩ := after_mul a l hl.counter bit
    obtain ⟨_,rv,rh⟩ := after_mul b r hr.counter bit'
    rw [← same.pc] at rv
    refine ⟨_,_,_,?_,lp.append lu,rp.append rv,lh,rh⟩
    rw [List.length_append]
    exact Nat.le_trans (Nat.add_le_add bound (show (jumpTrace a.cpu.pc false).length ≤ 1 from Nat.le_refl _))
      (Nat.le_add_right _ _)

theorem LoopHead.sq {u s : CPU} {i : Fin 64} (h : LoopHead u s i.val) :
    BeforeCall u s .square i (accum u (i.val + 1)) := ⟨h.state,h.pc,h.index,h.value⟩

theorem paired_round {x y : Addr} (a : Invocation x) (b : Invocation y) (same : SamePublic a.cpu b.cpu)
    (s t : CPU) (i : Fin 64) (hl : LoopHead a.cpu s i.val) (hr : LoopHead b.cpu t i.val) :
    ∃ u v events, events.length ≤ roundBound ∧ Path a.cpu s events u ∧
      Path b.cpu t events v ∧ Finished a.cpu u i ∧ Finished b.cpu v i := by
  obtain ⟨l,r,e,limit,lp,rp,ls,rs⟩ := call_pair a b same hl.sq hr.sq
  obtain ⟨lt,lh⟩ := tested_run a ls hl.index
  obtain ⟨rt,rh⟩ := tested_run b rs hr.index
  have pc : l.pc = r.pc := by rw [ls.pc,rs.pc,same.pc]
  rw [← test_public pc] at rt
  obtain ⟨u,v,f,bound,lu,rv,hu,hv⟩ := paired_bit a b same lh rh
  obtain ⟨_,ll,ld⟩ := finish_round a hu
  obtain ⟨_,rr,rd⟩ := finish_round b hv
  have next : u.pc = v.pc := by rw [hu.pc,hv.pc,same.pc]
  rw [← latch_public false next] at rr
  refine ⟨_,_,_,?_,lp.append (lt.append (lu.append ll)),rp.append (rt.append (rv.append rr)),ld,rd⟩
  simp only [List.length_append, observations_length]
  exact Nat.add_le_add limit (Nat.add_le_add (show bitCode.length ≤ 3 from Nat.le_refl _)
    (Nat.add_le_add bound (Nat.le_refl _)))

theorem paired_low_bits {x y : Addr} (a : Invocation x) (b : Invocation y) (same : SamePublic a.cpu b.cpu)
    (s t : CPU) (i : Nat) (fits : i < 64) (hl : LoopHead a.cpu s i) (hr : LoopHead b.cpu t i) :
    ∃ u v events, Path a.cpu s events u ∧ Path b.cpu t events v ∧
      LoopDone a.cpu u ∧ LoopDone b.cpu v ∧ events.length ≤ (i + 1) * roundBound := by
  induction i generalizing s t with
  | zero =>
    obtain ⟨_,_,_,bound,lp,rp,l,r⟩ := paired_round a b same s t ⟨0,fits⟩ hl hr
    exact ⟨_,_,_,lp,rp,l.1 rfl,r.1 rfl,by rw [Nat.one_mul]; exact bound⟩
  | succ i ih =>
    obtain ⟨u,v,e,bound,lp,rp,l,r⟩ := paired_round a b same s t ⟨i+1,fits⟩ hl hr
    obtain ⟨_,_,_,ll,rr,ld,rd,limit⟩ := ih u v (by omega) (l.2 i rfl) (r.2 i rfl)
    refine ⟨_,_,_,lp.append ll,rp.append rr,ld,rd,?_⟩
    rw [List.length_append,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add limit bound

end Crypto.BlsFp12CyclotomicPow.RISCV64
