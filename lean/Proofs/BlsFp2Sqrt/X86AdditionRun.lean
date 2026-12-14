import Proofs.BlsFp2Sqrt.X86ScalarRun
import Proofs.BlsFp2Inverse.X86AddStage

namespace Crypto.BlsFp2Sqrt.X86_64

variable [build : SqrtBuild]
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)
open X86 Crypto.Baseline

open Crypto.BlsFp2Inverse.X86_64 (AdditionResult return_keeps)
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.BlsFpMul.X86_64 (modulusWords)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.ChaCha20.X86_64 (execute returnInstr)
open Crypto.BlsFp2Mul.X86_64 (CapturedRegisters)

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

structure AdditionRegisters (s t : Cpu) : Prop extends CapturedRegisters s t where
  r13 : t.regs.get .r13 = s.regs.get .r13
  r14 : t.regs.get .r14 = s.regs.get .r14

private theorem add_keeps (s : Cpu) (live : s.ms = none) :
    AdditionRegisters s (execute fullCode s) := by
  let core := execute entryMoves s
  have running : core.ms = none := (prefix_effect s live).2.2.2.2.2.1
  have body (r : GPR) (outside : r ∉ clobbers) :
      (execute Crypto.BlsFpAdd.X86_64.Standard.body core).regs.get r = core.regs.get r := by
    apply body_keeps _ _ _ running
    intro i member t active
    obtain ⟨next, value⟩ := body_context i member t active
    exact ⟨next, value r (keeps_unclobbered i member r outside)⟩
  have prefixRegisters (r : GPR) (same : r = .rbx ∨ r = .rbp ∨ r = .r12 ∨ r = .r13 ∨ r = .r14) : core.regs.get r = s.regs.get r := by
    change (execute [Crypto.Poly1305.X86_64.move .rax .rdi, Crypto.Poly1305.X86_64.move .rdi .rdx,
      Crypto.Poly1305.X86_64.move .rdx .rsi, Crypto.Poly1305.X86_64.move .rsi .rax] s).regs.get r = _
    rcases same with rfl | rfl | rfl | rfl | rfl <;>
      simp (config := {decide := true}) [execute, Crypto.Poly1305.X86_64.move_effect,
        live, Regs.get_set_same, Regs.get_set_ne]
  have keep (r : GPR) (same : r = .rbx ∨ r = .rbp ∨ r = .r12 ∨ r = .r13 ∨ r = .r14) :
      (execute fullCode s).regs.get r = s.regs.get r := by
    have outside : r ∉ clobbers := by rcases same with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    have notSP : r ≠ .rsp := by rcases same with rfl | rfl | rfl | rfl | rfl <;> decide
    have notAX : r ≠ .rax := by rcases same with rfl | rfl | rfl | rfl | rfl <;> decide
    change (execute (entryMoves ++ program) s).regs.get r = _
    rw [Crypto.Poly1305.X86_64.execute_append, program_end, return_keeps _ _ notSP]
    have zero_keeps (t : Cpu) : (step zeroStatus t).regs.get r = t.regs.get r := by
      unfold zeroStatus
      cases stop : t.stopped <;>
        simp [step, stop, Op.lockIllegal, Operand.locked, Cpu.setReg, Cpu.setRip, Regs.get_set_ne,
          Value.writeView, notAX.symm, wellFormed2, Operand.isMem, Cpu.undefBit, Cpu.setFlags,
          Cpu.writeOperand, Cpu.halt]
    exact (zero_keeps _).trans ((body r outside).trans (prefixRegisters r same))
  exact ⟨⟨keep .rbx (by simp), keep .rbp (by simp), keep .r12 (by simp)⟩, keep .r13 (by simp), keep .r14 (by simp)⟩

theorem addition_run {base : Val} {c : Invocation base} {i : Site} {s entry : Cpu}
    (kind : (site i).routine = .addition) (reg : Entered c i s entry) (ctx : Context c entry)
    (left : (memoryWords entry (entry.regs.get .rdi)).value < modulus)
    (right : (memoryWords entry (entry.regs.get .rsi)).value < modulus) :
    let out := execute fullCode entry
    ∃ trace, LinkedReplay (family base) c.authority entry trace out ∧
      Crypto.P256.ModAdd.X86_64.Replay (codeBytes .addition) (additionAt base)
        c.authority entry fullCode trace out ∧
      Nonempty (AdditionResult entry out) ∧ AdditionRegisters entry out := by
  have args := scalar_at reg (.inr kind)
  have pc : entry.rip = additionAt base := by rw [reg.target, kind]; rfl
  obtain ⟨dst, lhs, rhs, sp, mem, _, codePC⟩ := prefix_effect entry reg.live
  have table : constantAddr (execute entryMoves entry) = (addPool base).base := by
    rw [constantAddr, codePC, pc]
    simp only [addPool, BitVec.add_assoc, ← BitVec.ofNat_add]
    rfl
  have slot := slot_valid c (destination i)
  have ret : (nestedReturn c.cpu).Valid :=
    regionSlice_valid _ _ _ (frame_valid c) (by change 1008 + 8 ≤ 1264; decide)
  have separate : (nestedReturn c.cpu).Disjoint (X86_64.slot c.cpu (destination i)) :=
    regionSlices_disjoint _ _ _ _ _ (frame_valid c)
      (by change 1008 + 8 ≤ 1016 + 48 * Fin.val (destination i); omega)
      (by have := (destination i).isLt; change 1016 + 48 * Fin.val (destination i) + 48 ≤ 1264; omega)
  have boundary : Boundary (execute entryMoves entry) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [lhs, memoryWords, mem] using left
    · simpa only [rhs, memoryWords, mem] using right
    · rw [table]; unfold memoryWords; rw [mem]; exact ctx.add_modulus
    · intro j
      rw [table, dst, args.dst]
      apply caller_outside_delta _ slot
      intro inside
      have pooled := caller_region_contains_offset _ c.addLiteral.extent j.val (by
        have := j.isLt; change j.val < 48; omega)
      exact c.exclusiveShared _ (.inl (slot_inside c _ _ inside)) (.inr (.inl (.inr (.inr (.inr (.inr (.inr pooled)))))))
    · intro j
      rw [sp, nested_stack_base reg, dst, args.dst]
      exact caller_outside_delta _ slot _ (fun inside => separate _
        ⟨caller_region_contains_offset _ ret j.val j.isLt, inside⟩)
    · rw [sp, mem, scalar_return reg]
      exact scalar_resume c i
  obtain ⟨events, path⟩ := entry_path pc (ctx.loaded .addition) reg.live (c.codeRights .addition) (addition_grants reg args)
  obtain ⟨memory, live, returns, stack, _⟩ := entry_serial entry reg.live boundary
  have numeric := Crypto.BlsFpAdd.residues_reference _ _ left right
  rw [Crypto.BlsFpAdd.reference, Crypto.BlsFpNeg.ofLE_words, Crypto.BlsFpNeg.ofLE_words] at numeric
  have valid : (Crypto.BlsFp2Mul.fieldRegion (entry.regs.get .rdx)).Valid := by
    rw [args.dst]
    exact slot
  have stored : Crypto.BlsFp2Mul.FieldWrite (byteView entry.mem) (byteView (execute fullCode entry).mem)
      (entry.regs.get .rdx) (Crypto.BlsFpAdd.addResidues (memoryWords entry (entry.regs.get .rdi))
        (memoryWords entry (entry.regs.get .rsi))) := by
    rw [memory]
    exact Crypto.BlsFp2Mul.written_twice _ _ _ _ valid
  exact ⟨events, lift_add path, path, ⟨⟨_, stored, numeric, returns, stack, live⟩⟩, add_keeps entry reg.live⟩

end Crypto.BlsFp2Sqrt.X86_64
