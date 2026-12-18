import Proofs.BlsMillerAdd.X86CyclePath

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 1700000
namespace Crypto.BlsMillerAdd.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.ModAdd.X86_64 (DataGrants)
open Crypto.BlsG2Double.X86_64 (FeatureProfile wrapperEvents)
open Crypto.BlsG2Add.X86_64 (CanRead CanWrite)
open Crypto.BlsMiller.X86_64 (Path Context wrapper_replay stream)
open Crypto.BlsMiller (Layout)
open Crypto.BlsFp12Conjugate (copiedRegion prefix_subset copied_outside)
open Crypto.Keccak256 (byteLength)

variable {s t : Cpu} {a b : Authority} {l : Layout} {src dst width : Val} {n : Nat}

theorem Started.loop (init : Started l s t src dst n width)
    (size : n = 24 ∨ n = 36) (target : canonical (s.rip + width) = true)
    (regions : (copiedRegion src n).Valid ∧ (copiedRegion dst n).Valid ∧
      (copiedRegion dst n).Disjoint (copiedRegion src n))
    (rd : CanRead (copiedRegion src n) a) (wr : CanWrite (copiedRegion dst n) a) :
    Loop t a n := by
  refine ⟨size,init.count,init.live,init.pc.symm ▸ target,?_,?_,?_,?_,?_⟩
  · rw [init.source]; exact regions.1
  · rw [init.target]; exact regions.2.1
  · rw [init.source,init.target]; exact regions.2.2
  · rw [init.source]; exact rd
  · rw [init.target]; exact wr

variable [FeatureProfile] {start other : Cpu} {own : Nat}

theorem heads : 308 < byteLength (stream true) ∧ 452 < byteLength (stream true) ∧
    489 < byteLength (stream true) := by
  cases ‹FeatureProfile› with
  | mk fast => cases fast <;> decide +kernel

def qEvents (s : Cpu) := wrapperEvents copyQ s ++ loopEvents (execute copyQ s) 24

theorem q_head (r : Ready start a l own s 297) : canonical (s.rip + 11#64) = true := by
  rw [r.pc,BitVec.add_assoc]
  exact ((r.ctx.codeRights (.piece .main ())).code 308 heads.1).1

theorem q_loop (r : Ready start a l own s 297) : Loop (execute copyQ s) a 24 := by
  have space := r.ctx.bounds.space
  have v := space.valid
  have kind := r.ctx.bounds.kind
  apply (q_setup r.pointers r.live).loop (by decide) (q_head r) (q_regions v kind)
  ·
    have src : copiedRegion l.q 24 = l.bank .affine := by simp [copiedRegion,Layout.bank,kind]
    rw [src]
    exact fun p hit => r.ctx.memory.reads p (.inl (.inr hit))
  · intro p hit
    exact r.ctx.memory.writes p (space.owned_bank (b:=.work) (by decide) p
      (staged_inside v true p (prefix_subset (n:=24) (count:=36) (by decide) hit)))

theorem q_path (r : Ready start a l own s 297) :
    Path true start a s (qEvents s) (afterQ s) ∧
    Ready start a l own (afterQ s) 326 ∧
    (qEvents s).length = copyQ.length + 24 * copyCycle.length := by
  have space := r.ctx.bounds.space
  have v := space.valid
  have kind := r.ctx.bounds.kind
  have init := q_setup r.pointers r.live
  have rights := r.ctx.codeRights (.piece .main ())
  have grants : DataGrants a copyQ s :=
    ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  obtain ⟨_,run,len,rfl⟩ := wrapper_replay cycles_checked.1 r.pc
    (r.ctx.code (.piece .main ())) rights grants init.live
  have pos : (execute copyQ s).rip = start.rip + 308#64 := by
    rw [init.pc,r.pc,BitVec.add_assoc]; rfl
  obtain ⟨rest,count⟩ := (q_loop r).path (off:=308) pos cycles_checked.2.1
    (run.keeps_code rights (r.ctx.code (.piece .main ()))) rights (Nat.le_refl 24)
  obtain ⟨mem,ptr,cursor,live⟩ := q_effect v kind r.pointers r.live (q_head r)
  refine ⟨?_,⟨?_,r.aligned,ptr,?_,live⟩,?_⟩
  · rw [← List.append_nil (qEvents s)]
    exact Path.piece .main (run.append rest) (.nil _)
  · apply r.ctx.advance
    intro p no
    rw [mem]
    apply copied_outside _ _ _ _ (q_regions v kind).2.1
    intro hit
    exact no (space.owned_bank (b:=.work) (by decide) p (staged_inside v true p (prefix_subset (n:=24) (count:=36) (by decide) hit)))
  · rw [cursor,r.pc,BitVec.add_assoc]; rfl
  · rw [qEvents,List.length_append,len,count]

theorem q_public (pc : start.rip = other.rip)
    (r : Ready start a l own s 297) (q : Ready other b l own t 297) :
    qEvents s = qEvents t := by
  have left := q_setup r.pointers r.live
  have right := q_setup q.pointers q.live
  have atPC : s.rip = t.rip := by rw [r.pc,q.pc,pc]
  have tail := (q_loop r).public (q_loop q) (by rw [left.pc,right.pc,atPC])
    (left.source.trans right.source.symm) (left.target.trans right.target.symm) (Nat.le_refl 24)
  have head : wrapperEvents copyQ s = wrapperEvents copyQ t := by
    simp only [copyQ,wrapperEvents,Crypto.KzgBitReversal.X86_64.move]
    rw [step_mov_reg_reg _ _ _ r.live,step_mov_reg_reg _ _ _ q.live]
    rw [step_mov_reg_reg _ _ _ (by exact r.live),step_mov_reg_reg _ _ _ (by exact q.live)]
    simp (config := {decide := true}) [Crypto.P256.ModAdd.X86_64.dataAccesses,
      Crypto.X86_64.dataAccesses,atPC,Crypto.X86_64.operandAccess]
  exact congrArg₂ List.append head tail

def tEvents (s : Cpu) := wrapperEvents copyT s ++ loopEvents (execute copyT s) 36

theorem t_head (r : Ready start a l own s 437) : canonical (s.rip + 15#64) = true := by
  rw [r.pc,BitVec.add_assoc]
  exact ((r.ctx.codeRights (.piece .main ())).code 452 heads.2.1).1

theorem t_loop (r : Ready start a l own s 437) : Loop (execute copyT s) a 36 := by
  have space := r.ctx.bounds.space
  have v := space.valid
  apply (t_setup r.pointers r.live).loop (by decide) (t_head r) (t_regions v)
  ·
    exact fun p hit => r.ctx.memory.reads p (.inr (.inl hit))
  · intro p hit
    exact r.ctx.memory.writes p (space.owned_bank (b:=.work) (by decide) p
      (staged_inside v false p hit))

theorem t_path (r : Ready start a l own s 437) :
    Path true start a s (tEvents s) (afterT s) ∧
    Ready start a l own (afterT s) 470 ∧
    (tEvents s).length = copyT.length + 36 * copyCycle.length := by
  have space := r.ctx.bounds.space
  have v := space.valid
  have init := t_setup r.pointers r.live
  have rights := r.ctx.codeRights (.piece .main ())
  have grants : DataGrants a copyT s :=
    ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  obtain ⟨_,run,len,rfl⟩ := wrapper_replay cycles_checked.2.2.1 r.pc
    (r.ctx.code (.piece .main ())) rights grants init.live
  have pos : (execute copyT s).rip = start.rip + 452#64 := by
    rw [init.pc,r.pc,BitVec.add_assoc]; rfl
  obtain ⟨rest,count⟩ := (t_loop r).path (off:=452) pos cycles_checked.2.2.2
    (run.keeps_code rights (r.ctx.code (.piece .main ()))) rights (Nat.le_refl 36)
  obtain ⟨mem,ptr,cursor,live⟩ := t_effect v r.pointers r.live (t_head r)
  refine ⟨?_,⟨?_,r.aligned,ptr,?_,live⟩,?_⟩
  · rw [← List.append_nil (tEvents s)]
    exact Path.piece .main (run.append rest) (.nil _)
  · apply r.ctx.advance
    intro p no
    rw [mem]
    apply copied_outside _ _ _ _ (t_regions v).2.1
    intro hit
    exact no (space.owned_bank (b:=.work) (by decide) p (staged_inside v false p hit))
  · rw [cursor,r.pc,BitVec.add_assoc]; rfl
  · rw [tEvents,List.length_append,len,count]

theorem t_public (pc : start.rip = other.rip)
    (r : Ready start a l own s 437) (q : Ready other b l own t 437) :
    tEvents s = tEvents t := by
  have left := t_setup r.pointers r.live
  have right := t_setup q.pointers q.live
  have atPC : s.rip = t.rip := by rw [r.pc,q.pc,pc]
  have tail := (t_loop r).public (t_loop q) (by rw [left.pc,right.pc,atPC])
    (left.source.trans right.source.symm) (left.target.trans right.target.symm) (Nat.le_refl 36)
  have head : wrapperEvents copyT s = wrapperEvents copyT t := by
    simp only [copyT,wrapperEvents,Crypto.KzgBitReversal.X86_64.move,
      ptr]
    rw [step_mov_reg_reg _ _ _ r.live,step_mov_reg_reg _ _ _ q.live]
    rw [Crypto.BlsFp2Neg.X86_64.lea_reg _ _ _ _ _ (by exact r.live),Crypto.BlsFp2Neg.X86_64.lea_reg _ _ _ _ _ (by exact q.live)]
    simp (config := {decide := true}) [Crypto.P256.ModAdd.X86_64.dataAccesses,
      Crypto.X86_64.dataAccesses,atPC,Crypto.X86_64.operandAccess]
  exact congrArg₂ List.append head tail

#print axioms Started.loop
#print axioms heads
#print axioms q_head
#print axioms q_loop
#print axioms q_path
#print axioms q_public
#print axioms t_head
#print axioms t_loop
#print axioms t_path
#print axioms t_public

end Crypto.BlsMillerAdd.X86_64
