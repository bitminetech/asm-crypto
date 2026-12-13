import Proofs.BlsFp2Inverse.X86AddOperands
import Proofs.BlsFpAdd.X86StandardEqual
import Proofs.BlsFp2Square.X86ScalarResult
import Proofs.BlsFp2Mul.X86ScalarRegisters

namespace Crypto.BlsFp2Inverse.X86_64

open X86 Crypto.Baseline

variable {fast : Bool}
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.BlsFpMul.X86_64 (modulusWords)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.ChaCha20.X86_64 (execute returnInstr)
open Crypto.BlsFp2Mul.X86_64 (CapturedRegisters)

theorem return_keeps (s : Cpu) (r : GPR) (away : r ≠ .rsp) :
    (step returnInstr s).regs.get r = s.regs.get r := by
  change (step ⟨.ret, 1⟩ s).regs.get r = _
  cases stopped : s.stopped <;>
    cases target : canonical (s.readMem .q (s.regs.get .rsp)) <;> cases machineError : s.ms <;>
    simp [step, stopped, Op.lockIllegal, target, machineError, Cpu.halt, Cpu.setReg, Value.writeView,
      Regs.get_set_ne, away.symm]

private theorem body_keeps (code : List Instr) (s : Cpu) (r : GPR) (live : s.ms = none)
    (localStep : ∀ i ∈ code, ∀ t : Cpu, t.ms = none →
      (step i t).ms = none ∧ (step i t).regs.get r = t.regs.get r) :
    (execute code s).regs.get r = s.regs.get r := by
  induction code generalizing s with
  | nil => rfl
  | cons i rest ih =>
    have effect := localStep i (by simp) s live
    exact (ih (step i s) effect.1 (fun j h t => localStep j (List.mem_cons_of_mem _ h) t)).trans effect.2


set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
open Crypto.BlsFpAdd.X86_64.Standard

private theorem add_keeps (s : Cpu) (live : s.ms = none) :
    CapturedRegisters s (execute fullCode s) := by
  let core := execute entryMoves s
  have running : core.ms = none := (prefix_effect s live).2.2.2.2.2.1
  have body (r : GPR) (outside : r ∉ clobbers) :
      (execute Crypto.BlsFpAdd.X86_64.Standard.body core).regs.get r = core.regs.get r := by
    apply body_keeps _ _ _ running
    intro i member t active
    obtain ⟨next, value⟩ := body_context i member t active
    exact ⟨next, value r (keeps_unclobbered i member r outside)⟩
  have prefixRegisters (r : GPR) (same : r = .rbx ∨ r = .rbp ∨ r = .r12) : core.regs.get r = s.regs.get r := by
    change (execute [Crypto.Poly1305.X86_64.move .rax .rdi, Crypto.Poly1305.X86_64.move .rdi .rdx,
      Crypto.Poly1305.X86_64.move .rdx .rsi, Crypto.Poly1305.X86_64.move .rsi .rax] s).regs.get r = _
    rcases same with rfl | rfl | rfl <;>
      simp (config := {decide := true}) [execute, Crypto.Poly1305.X86_64.move_effect,
        live, Regs.get_set_same, Regs.get_set_ne]
  have keep (r : GPR) (same : r = .rbx ∨ r = .rbp ∨ r = .r12) :
      (execute fullCode s).regs.get r = s.regs.get r := by
    have outside : r ∉ clobbers := by rcases same with rfl | rfl | rfl <;> decide +kernel
    have notSP : r ≠ .rsp := by rcases same with rfl | rfl | rfl <;> decide
    have notAX : r ≠ .rax := by rcases same with rfl | rfl | rfl <;> decide
    change (execute (entryMoves ++ program) s).regs.get r = _
    rw [Crypto.Poly1305.X86_64.execute_append, program_end, return_keeps _ _ notSP]
    have zero_keeps (t : Cpu) : (step zeroStatus t).regs.get r = t.regs.get r := by
      unfold zeroStatus
      cases stop : t.stopped <;>
        simp [step, stop, Op.lockIllegal, Operand.locked, Cpu.setReg, Cpu.setRip, Regs.get_set_ne,
          Value.writeView, notAX.symm, wellFormed2, Operand.isMem, Cpu.undefBit, Cpu.setFlags,
          Cpu.writeOperand, Cpu.halt]
    exact (zero_keeps _).trans ((body r outside).trans (prefixRegisters r same))
  exact ⟨keep .rbx (.inl rfl), keep .rbp (.inr (.inl rfl)), keep .r12 (.inr (.inr rfl))⟩

structure AdditionResult (entry out : Cpu) where
  answer : Crypto.BlsFpNeg.Words
  effect : Crypto.BlsFp2Mul.FieldWrite (byteView entry.mem) (byteView out.mem) (entry.regs.get .rdx) answer
  value : answer.value = ((memoryWords entry (entry.regs.get .rdi)).value +
    (memoryWords entry (entry.regs.get .rsi)).value) % modulus
  returns : out.rip = entry.mem.readSize .q (entry.regs.get .rsp)
  stack : out.regs.get .rsp = entry.regs.get .rsp + 8#64
  live : out.ms = none

theorem add_run {base : Val} {c : Invocation fast base} {before entry : Cpu}
    (regs : ChildRegisters fast .norm base c.cpu before entry) (ctx : CallContext c entry)
    (left : (memoryWords entry (entry.regs.get .rdi)).value < modulus)
    (right : (memoryWords entry (entry.regs.get .rsi)).value < modulus) :
    let out := execute fullCode entry
    ∃ trace, LinkedReplay (family fast base) c.authority entry trace out ∧
      Crypto.P256.ModAdd.X86_64.Replay (codeBytes fast .add) (codeBase fast base .add)
        c.authority entry fullCode trace out ∧
      Nonempty (AdditionResult entry out) ∧ CapturedRegisters entry out := by
  have pc : entry.rip = codeBase fast base .add := regs.pc.trans (target_image fast base .norm)
  have place : entry.regs.get .rdx = ((Slot.output 0).area (layout c.cpu)).base := regs.dest
  obtain ⟨dst, lhs, rhs, sp, mem, _, codePC⟩ := prefix_effect entry regs.live
  have table : constantAddr (execute entryMoves entry) = (addPool fast base).base := by
    rw [constantAddr, codePC, pc]
    simp only [addPool, BitVec.add_assoc, ← BitVec.ofNat_add]
    rfl
  have resultValid := slot_valid (valid_layout c) (.output 0) (by decide)
  have boundary : Boundary (execute entryMoves entry) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [lhs, memoryWords, mem] using left
    · simpa only [rhs, memoryWords, mem] using right
    · rw [table]; unfold memoryWords; rw [mem]; exact ctx.addPool
    · intro i
      rw [table, dst, place]
      apply caller_outside_delta _ resultValid
      intro cell
      exact c.noConstantsWrite _ (.inl (slot_inside (valid_layout c) (.output 0) (by decide) _ cell))
        (.inr (.inr (.inr (.inl (caller_region_contains_offset _ c.readAddPool.extent _ i.isLt)))))
    · intro i
      rw [sp, dst, ← nested_return_base regs.nested, place]
      apply caller_outside_delta _ resultValid
      intro cell
      have link := nested_return_inside c _ (caller_region_contains_offset _ (nested_return_valid c) _ i.isLt)
      exact c.outputStack _ ⟨slot_inside (valid_layout c) (.output 0) (by decide) _ cell,
        nestedFrame_inside c _ link⟩
    · rw [sp, mem, regs.returnAddress]
      exact c.canonicalResume .norm
  obtain ⟨events, path⟩ := entry_path pc (ctx.loaded .add) regs.live (c.codeRights .add) (add_grants regs)
  obtain ⟨memory, live, returns, stack, _⟩ := entry_serial entry regs.live boundary
  have numeric := Crypto.BlsFpAdd.residues_reference _ _ left right
  rw [Crypto.BlsFpAdd.reference, Crypto.BlsFpNeg.ofLE_words, Crypto.BlsFpNeg.ofLE_words] at numeric
  have valid : (Crypto.BlsFp2Mul.fieldRegion (entry.regs.get .rdx)).Valid := by
    rw [place]
    exact resultValid
  have stored : Crypto.BlsFp2Mul.FieldWrite (byteView entry.mem) (byteView (execute fullCode entry).mem)
      (entry.regs.get .rdx) (Crypto.BlsFpAdd.addResidues (memoryWords entry (entry.regs.get .rdi))
        (memoryWords entry (entry.regs.get .rsi))) := by
    rw [memory]
    exact Crypto.BlsFp2Mul.written_twice _ _ _ _ valid
  exact ⟨events, lift_add path, path, ⟨⟨_, stored, numeric, returns, stack, live⟩⟩, add_keeps entry regs.live⟩

end Crypto.BlsFp2Inverse.X86_64
