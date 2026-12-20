import Proofs.BlsKeyCacheFill.X86Move
import Proofs.BlsKeyCacheFill.Buffers

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64.Publish

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (leaWord lea_word_effect)

open Crypto.BlsKeyCacheFill (Word Buffers CopyAccess)
open Crypto.BlsKeyCacheFill.X86_64 (Steady src dst keyTested key_test copyWord keyMove key_move storeStatus tag_effect copy_prefix)
open Crypto.BlsFp12Conjugate (copyWords)

def pointHead := [leaWord .rcx .rsp 144 8,leaWord .rdx .r15 56 4]
def gate : List Instr := [⟨.bin .test .q (.reg .r8) (.reg .r8),3⟩,⟨.jcc .ne 189,6⟩]

def setValid : List Instr := storeStatus 1 ++ [⟨.jmp (.rel 12),2⟩]
def setInvalid : List Instr := storeStatus 2 ++ [⟨.jmp (.rel 145),5⟩]

structure Branch (s t : Cpu) : Prop where
  pc : t.rip = s.rip + if s.regs.get .r8 = 0#64 then 9#64 else 198#64
  regs : t.regs = s.regs
  mem : t.mem = s.mem
  live : t.ms = none

theorem branch (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 198#64) = true) :
    Branch s (execute gate s) := by
  have pc : (keyTested s).rip + 6#64 + 189 = s.rip + 198#64 := by
    simp only [keyTested,BitVec.add_assoc]; rfl
  simp only [gate,execute,List.foldl_cons,List.foldl_nil,key_test _ live]
  rw [step_jcc _ _ (show (keyTested s).ms = none from live) (by intro _; rwa [pc])]
  have condition : Cc.ne.eval (keyTested s).flags = !(s.regs.get .r8 == 0#64) := by
    simp [keyTested,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc_q]
  rw [condition]
  refine ⟨?_,rfl,rfl,live⟩
  change (if !(s.regs.get .r8 == 0#64) then (keyTested s).rip + 6#64 + 189
    else (keyTested s).rip + 6#64) = _
  rw [pc]
  by_cases h : s.regs.get .r8 = 0#64 <;> simp [h,keyTested,BitVec.add_assoc]

theorem point_head (s : Cpu) (live : s.ms = none) :
    let t := execute pointHead s
    Steady s t ∧ t.mem = s.mem ∧ t.rip = s.rip+12#64 ∧ src t = s.regs.get .rsp + 144#64 ∧
      dst t = s.regs.get .r15 + 56#64 ∧ t.regs.get .r8 = s.regs.get .r8 := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · constructor <;> simp (config := {decide := true}) [pointHead,
      execute,lea_word_effect,live,Regs.get_set_ne]
  all_goals simp (config := {decide := true}) [pointHead,src,dst,
      execute,lea_word_effect,live,Regs.get_set_same,Regs.get_set_ne,BitVec.add_assoc]

#print axioms branch
#print axioms point_head

end Crypto.BlsFastAggregateVerifyCached.X86_64.Publish
