import Proofs.BlsFpNeg.X86StandardPrefix
import Proofs.X86_64.WordExecution

namespace Crypto.BlsFpNeg.X86_64.Standard
open X86 Crypto.BlsFpNeg
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.ChaCha20.X86_64 (returnInstr)
open Crypto.X86_64 (word_step WordInst WordOp DataState project)

def zeroStatus : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩

def fullCode : List Instr := entryMoves ++ body ++ [zeroStatus, returnInstr]

theorem full_decodes :
    Crypto.BlsFpNeg.StandardImage.x86Instructions.mapM decodeChunk = some fullCode := by
  decide +kernel

theorem clear_step (s : Cpu) (live : s.ms = none) :
    let out := X86.step zeroStatus s
    out.ms = none ∧ out.rip = s.rip + 2 ∧ out.mem = s.mem ∧ out.regs = s.regs.set .rax 0 := by
  obtain ⟨proj, hl, rip⟩ := word_step (.rr .xor .rax .rax) s 2 live
  refine ⟨hl, rip, congrArg DataState.mem proj, ?_⟩
  simpa [WordInst.eval, WordOp.apply, DataState.put, project, DataState.word, zeroStatus] using congrArg DataState.regs proj

set_option maxRecDepth 8192 in
theorem entry_body_status (s : Cpu) (live : s.ms = none)
    (constant : memoryWords s (s.rip + BitVec.ofNat 64
      Crypto.BlsFpNeg.StandardImage.x86ModulusOffset) = modulusWords)
    (valid : (memoryWords s (s.regs.get .rdi)).value < modulus) :
    let a := memoryWords s (s.regs.get .rdi)
    let out := execute [zeroStatus] (execute body (execute entryMoves s))
    byteView out.mem = writeWords (byteView s.mem) (s.regs.get .rsi) (negateWords a) ∧
      out.ms = none ∧ out.regs.get .rax = 0#64 ∧
      (negateWords a).value = ethlibReference a.bytes := by
  obtain ⟨memory, running, reference⟩ := entry_body_ethlib s live constant valid
  obtain ⟨live', _, mem', regs'⟩ := clear_step (execute body (execute entryMoves s)) running
  simp only [execute, List.foldl_cons, List.foldl_nil] at mem' regs' live' memory ⊢
  refine ⟨?_, live', ?_, reference⟩
  · rw [mem']; exact memory
  · rw [regs', Regs.get_set_same]; rfl

#print axioms entry_body_status
#print axioms clear_step
end Crypto.BlsFpNeg.X86_64.Standard
