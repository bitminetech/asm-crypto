import Proofs.BlsSkToPk.RISCVSaved

namespace Crypto.BlsSkToPk.RISCV64
open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.Linked (Loaded Replay)
open Crypto.RISCV64.SailPort
open Crypto.BlsFp6Mul.RISCV64 (view restricted_scope)
open Crypto.ARM64.Imported (caller_region_contains_offset)
set_option maxRecDepth 18000
set_option maxHeartbeats 3500000
variable {base : Addr} {s t u : CPU}

open Crypto.BlsFp6Mul.RISCV64 (view_mem restricted_exec)
open Crypto.BlsG1Mul.Standard.RISCV64 (clipped_loaded)
open Crypto.X25519.Invert.RISCV64 (observations execute)
open Crypto.RISCV64.Linked (fragment_replay)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.BlsSkToPk.Image (riscvInstructions)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.Keccak256 (byteLength)

theorem Code.clipped (code : Code s t) (r : Resources s) :
    Loaded (imagesAt s) (view (scopeAt s) t).mem ∧
    CodeGrants riscvInstructions s.pc (view (scopeAt s) t) := by
  refine ⟨clipped_loaded _ _ _ code.loaded, r.start.rights.align,?_⟩
  have executable : t.mem.canExec s.pc (byteLength riscvInstructions + 2) = true :=
    (code.place .main).executable
  rw [view_mem,restricted_exec (by
    intro i hi
    exact .inl (sharedCode r _ ⟨.main,i,Nat.lt_add_right 2 hi,rfl⟩))]
  apply (allPerm_true_iff _ _ _ _).mpr
  intro i hi
  exact (allPerm_true_iff _ _ _ _).mp executable i (Nat.lt_add_right 2 hi)

def suffixPC (s : CPU) := s.pc + if accepted (key s) then 130#64 else 132#64
def finalBlock (s t : CPU) := if accepted (key s) then execute success t else t
def suffixTrace (s t : CPU) : Events :=
  (if accepted (key s) then observations success t else []) ++ observations restore (finalBlock s t)

structure ReturnSite (s t : CPU) : Prop where
  pc : t.pc = suffixPC s
  stack : t.reg 2#5 = (layoutAt s).low
  saved : Saved s t
  bad : accepted (key s) = false → t.reg 10#5 = status (key s)

theorem ReturnSite.clipped (h : ReturnSite s t) (r : Resources s) :
    ReturnSite s (view (scopeAt s) t) := by
  refine ⟨h.pc,h.stack,?_,h.bad⟩
  intro p hit
  exact (owned (scopeAt s) t.mem p (.inl (r.savedInside p hit))).trans (h.saved p hit)

theorem suffix_length (s t : CPU) : (suffixTrace s t).length ≤ 16 := by
  rw [suffixTrace,List.length_append,restore_length]
  split
  · rw [success_length]
  · decide

theorem suffix_public {a b : CPU} (h : ReturnSite s a) (g : ReturnSite t b)
    (pc : s.pc = t.pc) (stack : s.reg 2#5 = t.reg 2#5)
    (same : accepted (key s) = accepted (key t)) : suffixTrace s a = suffixTrace t b := by
  have p : a.pc = b.pc := by rw [h.pc,g.pc,suffixPC,suffixPC,pc,same]
  have q : a.reg 2#5 = b.reg 2#5 := by rw [h.stack,g.stack,layoutAt,layoutAt,stack]
  simp only [suffixTrace,finalBlock,same]
  split
  · rw [(success_events a).2,(success_events b).2,p,restore_public (s:=execute success a)
      (t:=execute success b) (by rw [(success_effect a).2.2.2,(success_effect b).2.2.2,p])
      (by rw [(success_effect a).2.2.1,(success_effect b).2.2.1,q])]
  · rw [restore_public p q]

theorem exit_replay (r : Resources s) (h : ReturnSite s t) (code : Loaded (imagesAt s) t.mem)
    (grant : CodeGrants riscvInstructions s.pc t) :
    ∃ u, Replay (imagesAt s) t (suffixTrace s t) u ∧ Restored s (finalBlock s t) u ∧
      u.mem = t.mem ∧ u.reg 10#5 = status (key s) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,ok,last⟩ := fragments s
  have start : Replay (imagesAt s) t (if accepted (key s) then observations success t else [])
      (finalBlock s t) ∧ (finalBlock s t).pc = s.pc + 132#64 ∧
      (finalBlock s t).reg 2#5 = (layoutAt s).low ∧ (finalBlock s t).mem = t.mem ∧
      (finalBlock s t).reg 10#5 = status (key s) := by
    have pc := h.pc
    unfold suffixPC at pc
    unfold finalBlock
    split <;> rename_i cond
    · rw [if_pos cond] at pc
      obtain ⟨ret,mem,sp,pos⟩ := success_effect t
      exact ⟨fragment_replay ok pc code grant (success_events t).1,by rw [pos,pc,BitVec.add_assoc];rfl,
        sp.trans h.stack,mem,by rw [ret,accepted_status,if_pos cond]⟩
    · rw [if_neg cond] at pc
      exact ⟨.nil _,pc,h.stack,rfl,h.bad (Bool.eq_false_iff.mpr cond)⟩
  obtain ⟨path,pc,sp,mem,ret⟩ := start
  have saved : Saved s (finalBlock s t) := by unfold Saved;rw [mem];exact h.saved
  obtain ⟨grants,endState⟩ := load_slots r saved sp
  have keep : CodeGrants riscvInstructions s.pc (finalBlock s t) :=
    ⟨grant.align,by rw [mem]; exact grant.executable⟩
  have tail := fragment_replay last pc (path.keeps_code code) keep grants
  exact ⟨_,path.append tail,endState,endState.memory.trans mem,endState.status.trans ret⟩

end Crypto.BlsSkToPk.RISCV64
