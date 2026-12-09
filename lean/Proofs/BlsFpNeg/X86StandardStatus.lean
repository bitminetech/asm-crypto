import Proofs.BlsFpNeg.X86StandardPrefix
import Proofs.X86_64.WordExecution
import Proofs.BlsFpNeg.X86StandardRules

namespace Crypto.BlsFpNeg.X86_64.Standard
open X86 Crypto.BlsFpNeg
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.ChaCha20.X86_64 (returnInstr return_effect)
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

theorem body_frame (instructions : List Instr) (s : Cpu) (live : s.ms = none)
    (within : ∀ i ∈ instructions, i ∈ body) (r : GPR) (kept : r ∉ clobbers) :
    (execute instructions s).regs.get r = s.regs.get r := by
  induction instructions generalizing s with
  | nil => rfl
  | cons i tail ih =>
    obtain ⟨after, unchanged⟩ := body_context i (within _ (by simp)) s live
    exact (ih _ after (fun i hi => within i (List.mem_cons_of_mem _ hi))).trans
      (unchanged r (keeps_unclobbered i (within _ (by simp)) r kept))

private theorem execute_append (a b : List Instr) (s : Cpu) :
    execute (a ++ b) s = execute b (execute a s) := by simp only [execute, List.foldl_append]

set_option maxRecDepth 8192 in
theorem entry_serial (s : Cpu) (live : s.ms = none)
    (constant : memoryWords s (s.rip + BitVec.ofNat 64
      Crypto.BlsFpNeg.StandardImage.x86ModulusOffset) = modulusWords)
    (valid : (memoryWords s (s.regs.get .rdi)).value < modulus)
    (canonicalReturn : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (apart : ∀ i : Fin 8, 48 ≤ (s.regs.get .rsp + BitVec.ofNat 64 i.val - s.regs.get .rsi).toNat) :
    let out := execute fullCode s
    byteView out.mem = writeWords (byteView s.mem) (s.regs.get .rsi)
      (negateWords (memoryWords s (s.regs.get .rdi))) ∧
    out.ms = none ∧ out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    out.regs.get .rsp = s.regs.get .rsp + 8#64 ∧ out.regs.get .rax = 0#64 ∧
    (negateWords (memoryWords s (s.regs.get .rdi))).value =
      ethlibReference (memoryWords s (s.regs.get .rdi)).bytes := by
  let mid := execute entryMoves s
  let written := execute body mid
  let cleared := step zeroStatus written
  obtain ⟨_, _, prefixSp, _, prefixLive, _⟩ := prefix_effect s live
  have bodySp : written.regs.get .rsp = s.regs.get .rsp :=
    (body_frame body mid prefixLive (fun _ h => h) .rsp (by simp [clobbers])).trans prefixSp
  obtain ⟨memory, running, status, reference⟩ := entry_body_status s live constant valid
  have clearedMemory : byteView cleared.mem = writeWords (byteView s.mem) (s.regs.get .rsi)
      (negateWords (memoryWords s (s.regs.get .rdi))) := by
    simpa [cleared, written, mid, execute] using memory
  have clearedLive : cleared.ms = none := by simpa [cleared, written, mid, execute] using running
  have clearedStatus : cleared.regs.get .rax = 0#64 := by
    simpa [cleared, written, mid, execute] using status
  obtain ⟨_, _, _, regs⟩ := clear_step written (by simpa [written, mid] using (entry_body_serial s live constant valid).2.1)
  have clearedSp : cleared.regs.get .rsp = s.regs.get .rsp := by
    change (step zeroStatus written).regs.get .rsp = _
    rw [regs, Regs.get_set_ne]
    exact bodySp
    decide
  have link : cleared.mem.readSize .q (cleared.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
    rw [clearedSp, byteView_read64, byteView_read64, clearedMemory, writeWords]
    exact read64_eq_of_cells _ (fun i => writeWords_outside _ _ _ _ _ (apart i))
  have ready : cleared.stopped = false := by simp [Cpu.stopped, clearedLive]
  have retEffect := return_effect cleared ready (by rw [link]; exact canonicalReturn)
  have execution : execute fullCode s = step returnInstr cleared := by
    simp only [fullCode, execute_append]
    rfl
  rw [execution, retEffect]
  refine ⟨clearedMemory, clearedLive, link, ?_, ?_, reference⟩
  · rw [Regs.get_set_same, clearedSp]
  · rw [Regs.get_set_ne, clearedStatus]; decide

set_option maxHeartbeats 3000000 in
theorem prefix_preserves (s : Cpu) (live : s.ms = none) (r : GPR)
    (rax : r ≠ .rax) (rdi : r ≠ .rdi) (rsi : r ≠ .rsi) :
    (execute entryMoves s).regs.get r = s.regs.get r := by
  change (execute [⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩,
      ⟨.mov .q (.reg .rdi) (.reg .rsi), 3⟩,
      ⟨.mov .q (.reg .rsi) (.reg .rax), 3⟩] s).regs.get r = _
  simp (config := {decide := true}) [execute, Crypto.Poly1305.X86_64.step_mov, live,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Value.writeView,
    Regs.get_set_ne, rax, rdi, rsi, Ne.symm rax, Ne.symm rdi, Ne.symm rsi]

#print axioms prefix_preserves
#print axioms entry_serial
#print axioms entry_body_status
#print axioms clear_step
end Crypto.BlsFpNeg.X86_64.Standard
