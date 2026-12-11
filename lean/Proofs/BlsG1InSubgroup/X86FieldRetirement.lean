import Proofs.BlsG1InSubgroup.X86ScalarComplete

namespace Crypto.BlsG1InSubgroup.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView savedReg)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.BlsFpNeg.ARM64 (writeWords)
open Crypto.BlsFp2Mul (fieldValue FieldWrite)
open Crypto.BlsG1Double (Operation)

set_option maxRecDepth 16000

structure FieldRetirement (op : Operation) (s t : Cpu) : Prop where
  pc : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  live : t.ms = none
  stack : t.regs.get .rsp = s.regs.get .rsp + 8#64
  saved : ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i)
  value : fieldValue (byteView t.mem) (s.regs.get .rdx) =
    op.residue (fieldValue (byteView s.mem) (s.regs.get .rdi)) (fieldValue (byteView s.mem) (s.regs.get .rsi))
  frame : ∀ p, ¬(fieldSpill s).Contains p → ¬(outField s).Contains p →
    (byteView t.mem).cells p = (byteView s.mem).cells p

namespace StandardMul

open Crypto.BlsFpMul.X86_64.StandardCall
open Crypto.BlsG1Double.Standard.X86_64 (words_view)

theorem retirement {s t : Cpu} {a : Authority} {answer : Words}
    (placement : FieldPlacement a s) (result : NativeResult s t answer) : FieldRetirement .mul s t := by
  have left := save_words placement placement.leftValid placement.leftApart (by decide : 48 ≤ 48)
  have right := save_words placement placement.rightValid placement.rightApart (by decide : 48 ≤ 48)
  change wordsAt (afterSave s).mem (s.regs.get .rdi) = wordsAt s.mem (s.regs.get .rdi) at left
  change wordsAt (afterSave s).mem (s.regs.get .rsi) = wordsAt s.mem (s.regs.get .rsi) at right
  have arithmetic := result.value
  rw [left,right,pack_words,pack_words] at arithmetic
  have field (p : Val) : (readLimbs s.mem p).value = fieldValue (byteView s.mem) p := by
    unfold fieldValue
    rw [← words_view]
    rfl
  rw [field,field] at arithmetic
  have store : FieldWrite (byteView (afterSave s).mem) (byteView t.mem) (s.regs.get .rdx) answer := by
    rw [result.memory]
    exact FieldWrite.of_store _ _ _ placement.outputValid
  refine ⟨result.returns,result.live,result.stack,?_,?_,?_⟩
  · intro i
    fin_cases i
    · exact result.rbx
    · exact result.rbp
    · exact result.r12
    · exact result.r13
    · exact result.r14
    · exact result.r15
  · unfold fieldValue at ⊢
    rw [store.result]
    exact arithmetic
  · intro p noSpill noResult
    exact (store.outside p noResult).trans (save_frame placement p noSpill)

#print axioms retirement

end StandardMul

namespace ADXMul

open Crypto.BlsFpMul.X86_64.ADX
open Crypto.BlsG1Double.Standard.X86_64.ADX (words_view)

theorem retirement {s t : Cpu} {a : Authority} {answer : Words}
    (placement : FieldPlacement a s) (result : NativeResult s t answer) : FieldRetirement .mul s t := by
  have left := save_words placement placement.leftValid placement.leftApart (by decide : 48 ≤ 48)
  have right := save_words placement placement.rightValid placement.rightApart (by decide : 48 ≤ 48)
  change wordsAt (afterSave s).mem (s.regs.get .rdi) = wordsAt s.mem (s.regs.get .rdi) at left
  change wordsAt (afterSave s).mem (s.regs.get .rsi) = wordsAt s.mem (s.regs.get .rsi) at right
  have arithmetic := result.value
  rw [left,right,pack_words,pack_words] at arithmetic
  have field (p : Val) : (readLimbs s.mem p).value = fieldValue (byteView s.mem) p := by
    unfold fieldValue
    rw [← words_view]
    rfl
  rw [field,field] at arithmetic
  have store : FieldWrite (byteView (afterSave s).mem) (byteView t.mem) (s.regs.get .rdx) answer := by
    rw [result.memory]
    exact FieldWrite.of_store _ _ _ placement.outputValid
  refine ⟨result.returns,result.live,result.stack,?_,?_,?_⟩
  · intro i
    fin_cases i
    · exact result.rbx
    · exact result.rbp
    · exact result.r12
    · exact result.r13
    · exact result.r14
    · exact result.r15
  · unfold fieldValue at ⊢
    rw [store.result]
    exact arithmetic
  · intro p noSpill noResult
    exact (store.outside p noResult).trans (save_frame placement p noSpill)

#print axioms retirement

end ADXMul

namespace Add

open Crypto.BlsFpAdd.X86_64.Standard
open Crypto.BlsFpAdd (addResidues residues_reference)
open Crypto.ChaCha20.X86_64 (execute returnInstr return_effect)
open Crypto.BlsG1Double.Standard.X86_64 (words_view)

private theorem body_keeps (r : GPR) (safe : r ∉ clobbers)
    (code : List Instr) (subset : ∀ i ∈ code, i ∈ body) (s : Cpu) (live : s.ms = none) :
    (execute code s).ms = none ∧ (execute code s).regs.get r = s.regs.get r := by
  induction code generalizing s with
  | nil => exact ⟨live,rfl⟩
  | cons i rest ih =>
    have inside := subset i (by simp)
    obtain ⟨active,preserves⟩ := body_context i inside s live
    obtain ⟨done,stored⟩ := ih (fun j h => subset j (List.mem_cons_of_mem _ h)) _ active
    exact ⟨done,stored.trans (preserves r (keeps_unclobbered i inside r safe))⟩

private theorem keeps_saved (s : Cpu) (live : s.ms = none) (i : Fin 6) :
    (execute fullCode s).regs.get (savedReg i) = s.regs.get (savedReg i) := by
  let mid := execute entryMoves s
  have midLive : mid.ms = none := (prefix_effect s live).2.2.2.2.2.1
  have unchanged : mid.regs.get (savedReg i) = s.regs.get (savedReg i) := by
    change (execute [⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩,
      ⟨.mov .q (.reg .rdi) (.reg .rdx), 3⟩, ⟨.mov .q (.reg .rdx) (.reg .rsi), 3⟩,
      ⟨.mov .q (.reg .rsi) (.reg .rax), 3⟩] s).regs.get (savedReg i) = _
    fin_cases i <;> simp (config := {decide := true}) [execute, Crypto.Poly1305.X86_64.step_mov,
      live,Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setRip,
      Value.writeView,savedReg,Regs.get_set_ne]
  have noClobber : ∀ j : Fin 6, savedReg j ∉ clobbers := by decide +kernel
  have noStack : ∀ j : Fin 6, savedReg j ≠ .rsp := by decide +kernel
  obtain ⟨bodyLive,bodySame⟩ := body_keeps (savedReg i) (noClobber i)
    body (fun _ h => h) mid midLive
  let final := execute body mid
  have finalLive : final.ms = none := bodyLive
  have clear : (step zeroStatus final).regs.get (savedReg i) = final.regs.get (savedReg i) := by
    fin_cases i <;> simp (config := {decide := true}) [zeroStatus,step,Cpu.stopped,finalLive,Cpu.writeOperand,
      Cpu.setReg,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,savedReg,Regs.get_set_ne]
  have preservRet (u : Cpu) (r : GPR) (away : r ≠ .rsp) :
      (step returnInstr u).regs.get r = u.regs.get r := by
    change (step ⟨.ret,1⟩ u).regs.get r = _
    cases stopped : u.stopped <;>
      cases target : canonical (u.readMem .q (u.regs.get .rsp)) <;> cases machineError : u.ms <;>
      simp [step,stopped,Op.lockIllegal,target,machineError,Cpu.halt,Cpu.setReg,Value.writeView,
        Regs.get_set_ne,away.symm]
  unfold fullCode
  simp only [execute,List.foldl_append]
  change (execute code mid).regs.get (savedReg i) = _
  rw [program_end]
  exact (preservRet _ _ (noStack i)).trans (clear.trans (bodySame.trans unchanged))

attribute [local irreducible] execute

set_option maxHeartbeats 600000 in
theorem retirement {a : Authority} {s : Cpu} (placement : FieldPlacement a s) (live : s.ms = none)
    (ready : Boundary (execute entryMoves s)) : FieldRetirement .add s (execute fullCode s) := by
  obtain ⟨mem,active,ret,stack,_⟩ := entry_serial s live ready
  have entrance := prefix_effect s live
  have word (p : Val) : memoryWords (execute entryMoves s) p = memoryWords s p := by
    unfold memoryWords
    rw [entrance.2.2.2.2.1]
  have left := ready.left
  have right := ready.right
  rw [word,entrance.2.1] at left
  rw [word,entrance.2.2.1] at right
  have first := FieldWrite.of_store (byteView s.mem) (s.regs.get .rdx)
    (Crypto.BlsFpSub.addLimbs (memoryWords s (s.regs.get .rdi)) (memoryWords s (s.regs.get .rsi))).1
    placement.outputValid
  let intermediate := writeWords (byteView s.mem) (s.regs.get .rdx)
    (Crypto.BlsFpSub.addLimbs (memoryWords s (s.regs.get .rdi)) (memoryWords s (s.regs.get .rsi))).1
  let sum := addResidues (memoryWords s (s.regs.get .rdi)) (memoryWords s (s.regs.get .rsi))
  have outMemory : byteView (execute fullCode s).mem = writeWords intermediate (s.regs.get .rdx) sum := mem
  have last := FieldWrite.of_store intermediate (s.regs.get .rdx) sum placement.outputValid
  refine ⟨ret,active,stack,keeps_saved s live,?_,?_⟩
  · have value : sum.value = Operation.residue .add
        (fieldValue (byteView s.mem) (s.regs.get .rdi)) (fieldValue (byteView s.mem) (s.regs.get .rsi)) := by
      have arithmetic := residues_reference _ _ left right
      rw [Crypto.BlsFpAdd.reference, Crypto.BlsFpNeg.ofLE_words, Crypto.BlsFpNeg.ofLE_words] at arithmetic
      unfold fieldValue
      rw [← words_view, ← words_view]
      exact arithmetic
    have contents := (congrArg (fun m => Crypto.BlsFpNeg.ARM64.readWords m (s.regs.get .rdx)) outMemory).trans last.result
    exact (congrArg Words.value contents).trans value
  · intro p _ outside
    have byte := congrArg (fun m : Arm64.Memory => m.cells p) outMemory
    exact byte.trans ((last.outside p outside).trans (first.outside p outside))

#print axioms retirement

end Add

end Crypto.BlsG1InSubgroup.X86_64
