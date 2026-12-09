import Proofs.BlsFpSub.X86StandardBody
import Proofs.BlsFpSub.X86StandardEntryPath
import Proofs.X86_64.WordExecution
namespace Crypto.BlsFpSub.X86_64.Standard
open X86
open Crypto.X25519.Add (Word)
open Crypto.BlsFpNeg (Words modulusWords)
open Crypto.BlsFpNeg.X86_64 (memoryWords writeWords nthWord)
open Crypto.ChaCha20.X86_64 (execute returnInstr return_effect)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside)
open Crypto.X86_64 (byteView byteView_read64 word_step WordInst WordOp DataState project)
private theorem clear_step (s : Cpu) (live : s.ms = none) :
    let out := X86.step zeroStatus s
    out.ms = none ∧ out.rip = s.rip + 2 ∧ out.mem = s.mem ∧ out.regs = s.regs.set .rax 0 := by
  obtain ⟨proj, hl, rip⟩ := word_step (.rr .xor .rax .rax) s 2 live
  refine ⟨hl, rip, congrArg DataState.mem proj, ?_⟩
  simpa [WordInst.eval, WordOp.apply, DataState.put, project, DataState.word, zeroStatus] using congrArg DataState.regs proj

private theorem preserved_read64 (m : Arm64.Memory) (out p : Word) (words : Words)
    (apart : ∀ i : Fin 8, 48 ≤ (p + BitVec.ofNat 64 i.val - out).toNat) :
    (writeWords m out words).read64 p = m.read64 p :=
  read64_eq_of_cells _ (fun i => writeWords_outside m out (nthWord words) 6 _ (apart i))

private theorem body_stack (s : Cpu) (live : s.ms = none) :
    (execute body s).regs.get .rsp = s.regs.get .rsp := by
  have all : body.all (fun i => keeps i .rsp) = true := by decide +kernel
  have go (ops : List Instr) (inside : ∀ i ∈ ops, i ∈ body) (start : Cpu) (running : start.ms = none) :
      (execute ops start).regs.get .rsp = start.regs.get .rsp := by
    induction ops generalizing start with
    | nil => rfl
    | cons i rest ih =>
      have hit := inside i (by simp)
      have good := List.all_eq_true.mp all i hit
      obtain ⟨next, regs⟩ := body_context i hit start running
      change (execute rest (step i start)).regs.get .rsp = _
      exact (ih (fun j member => inside j (by simp [member])) (step i start) next).trans (regs .rsp good)
  exact go body (by simp) s live

structure Boundary (s : Cpu) : Prop where
  constant : memoryWords s (modulusAddress s.rip) = modulusWords
  constantApart : PoolOutside s
  returnApart : ∀ i : Fin 8, 48 ≤ (s.regs.get .rsp + BitVec.ofNat 64 i.val - s.regs.get .rdi).toNat
  returnCanonical : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true

private theorem execute_append (front tail : List Instr) (s : Cpu) :
    execute (front ++ tail) s = execute tail (execute front s) := by simp only [execute, List.foldl_append]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem serial (s : Cpu) (live : s.ms = none) (boundary : Boundary s) :
    let out := execute code s
    byteView out.mem = writeWords (byteView s.mem) (s.regs.get .rdi)
      (subtractResidues (memoryWords s (s.regs.get .rsi)) (memoryWords s (s.regs.get .rdx))) ∧
    out.ms = none ∧ out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    out.regs.get .rsp = s.regs.get .rsp + 8#64 ∧ out.regs.get .rax = 0#64 := by
  let written := execute body s
  obtain ⟨memory, writtenLive⟩ := body_serial s live boundary.constant boundary.constantApart
  have stack := body_stack s live
  change written.regs.get .rsp = s.regs.get .rsp at stack
  have link : written.mem.readSize .q (written.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
    rw [stack, byteView_read64, byteView_read64, memory]
    exact preserved_read64 _ _ _ _ boundary.returnApart
  let cleared := X86.step zeroStatus written
  obtain ⟨clearLive, _, clearMem, clearRegs⟩ := clear_step written writtenLive
  have clearStack : cleared.regs.get .rsp = s.regs.get .rsp := by
    change (X86.step zeroStatus written).regs.get .rsp = _
    simp [clearRegs, Regs.get_set_ne, stack]
  have clearLink : cleared.mem.readSize .q (cleared.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
    rw [clearStack, show cleared.mem = written.mem from clearMem]
    simpa [stack] using link
  have running : cleared.stopped = false := by
    change (X86.step zeroStatus written).stopped = false
    simp [Cpu.stopped, clearLive]
  have targetOK : canonical (cleared.mem.readSize .q (cleared.regs.get .rsp)) = true := by
    rw [clearLink]
    exact boundary.returnCanonical
  have last := return_effect cleared running targetOK
  unfold code
  simp only [execute_append]
  change byteView (execute [zeroStatus, returnInstr] written).mem = _ ∧ _
  have split : execute [zeroStatus, returnInstr] written = X86.step returnInstr cleared := by
    simp only [execute, List.foldl_cons, List.foldl_nil, cleared]
  rw [split, last]
  exact ⟨by rw [clearMem]; exact memory, clearLive, clearLink,
    by rw [Regs.get_set_same, clearStack], by simp [cleared, clearRegs, Regs.get_set_ne, Regs.get_set_same]⟩

#print axioms serial
end Crypto.BlsFpSub.X86_64.Standard
