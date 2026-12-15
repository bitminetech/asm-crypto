import Proofs.BlsAggregateKeys.X86Move
namespace Crypto.BlsAggregateKeys.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace observes_eq parent_trace_append)
open Crypto.Poly1305.X86_64 (localAccesses)
set_option maxRecDepth 17000
set_option maxHeartbeats 2900000

theorem copy_public (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (idx : s.regs.get .rcx = t.regs.get .rcx) :
    parentTrace transfer s = parentTrace transfer t := by
  simp only [transfer,parentTrace,observes_eq]
  rw [step_mov_reg_mem .q .rax _ ls rfl,step_mov_reg_mem .q .rax _ lt rfl]
  simp (config := {decide := true}) [localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,indexAt,Ea.addr,Ea.offset,
    Regs.get_set_ne,Scale.toVal,Size.bytes,BitVec.add_assoc,pc,sp,idx]

theorem count_public (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) : parentTrace countBack s = parentTrace countBack t := by
  have a := (lowered_effect s ls).2.2.1
  have b := (lowered_effect t lt).2.2.1
  unfold lowered at a b
  simp only [countBack,parentTrace,a,b,pc]
  rfl

theorem repeat_public (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (idx : s.regs.get .rcx = t.regs.get .rcx) :
    parentTrace repeatWord s = parentTrace repeatWord t := by
  obtain ⟨_,_,_,_,_,_,a,b⟩ := word_step s ls
  obtain ⟨_,_,_,_,_,_,c,d⟩ := word_step t lt
  rw [repeatWord,parent_trace_append,parent_trace_append,copy_public s t ls lt pc sp idx,
    count_public _ _ b d (by rw [a,c,pc])]

theorem transfer_public (s t : Cpu)
    (a : ∀ i ≤ 18, Copied s (copied s i) i) (b : ∀ i ≤ 18, Copied t (copied t i) i)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (n : Nat) (bound : n ≤ 18) :
    transferTrace s n = transferTrace t n ∧ (transferTrace s n).length = 4*n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨eq,len⟩ := ih (by omega)
    have x := a n (by omega)
    have y := b n (by omega)
    have e := repeat_public (copied s n) (copied t n) x.live y.live (by rw [x.pc,y.pc,pc])
      (by rw [x.stack,y.stack,sp]) (by rw [x.index,y.index])
    rw [transferTrace,transferTrace,List.length_append,len,eq,e]
    rw [Nat.mul_succ]
    exact ⟨rfl,rfl⟩

end Crypto.BlsAggregateKeys.X86_64
