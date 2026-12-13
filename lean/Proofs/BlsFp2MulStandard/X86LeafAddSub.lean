import Proofs.BlsFp2MulStandard.X86Leaf
import Proofs.BlsFpSub.X86StandardEqual

namespace Crypto.BlsFp2MulStandard.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute returnInstr)
open Crypto.X86_64 (Event byteView)
open Crypto.BlsFpNeg (modulus ofLE_words)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.BlsFp2Mul (FieldWrite fieldRegion written_twice)
open Crypto.BlsFp2Mul.X86_64 (CapturedRegisters)

private theorem return_keeps (s : Cpu) (r : GPR) (away : r ≠ .rsp) :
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


attribute [local irreducible] actualEntry
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
section Add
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

theorem run_add {sha : Bool} {base : Val} (c : Invocation sha base) {curr : Cpu} (site : Site)
    (op : site.op = .add) (ptrs : Pointers c.cpu curr) (ready : CallReady sha site c.cpu curr)
    (placed : Placed sha c.cpu (actualEntry sha site c.cpu curr) c.authority)
    (pool : PoolReady sha c.cpu (actualEntry sha site c.cpu curr))
    (left : (memoryWords (actualEntry sha site c.cpu curr) (srcA (actualEntry sha site c.cpu curr))).value < modulus)
    (right : (memoryWords (actualEntry sha site c.cpu curr) (srcB (actualEntry sha site c.cpu curr))).value < modulus) :
    let entry := actualEntry sha site c.cpu curr
    let out := execute (leafCode sha .add) entry
    ∃ events, Path sha c.cpu c.authority entry events out ∧
      Nonempty (ScalarResult sha .add entry out) ∧ CapturedRegisters entry out ∧
      LeafObservation sha .add c.cpu c.authority entry events := by
  let entry := actualEntry sha site c.cpu curr
  have pc : entry.rip = imageAddress sha c.cpu.rip .add := by
    have h := ready.callee
    rw [op] at h
    exact h
  have d := ready.destination.trans (ptrs.resolve site.arguments.result)
  have win := leaf_windows c site ptrs ready
  obtain ⟨dst, lhs, rhs, sp, mem, active, codePC⟩ := prefix_effect entry ready.live
  have table : constantAddr (execute entryMoves entry) =
      (poolRegion sha c.cpu .add).base := by
    rw [constantAddr, codePC, pc]
    simp only [poolRegion, BitVec.add_assoc, ← BitVec.ofNat_add]
    rfl
  have boundary : Boundary (execute entryMoves entry) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [lhs, memoryWords, mem, srcA] using left
    · simpa only [rhs, memoryWords, mem, srcB] using right
    · rw [table]; unfold memoryWords; rw [mem]; exact pool.words .add
    · intro i
      rw [table, dst, d]
      rw [← op]
      exact pool_distance c site i.val (by simpa only [op, poolRegion] using i.isLt)
    · simpa only [sp, dst, dest] using win.linkOutside
    · simpa only [sp, mem] using win.returnOK
  have constants : ∀ j < 48, canonical ((imageAddress sha c.cpu.rip .add +
      BitVec.ofNat 64 Crypto.BlsFpAdd.StandardImage.x86ModulusOffset) + BitVec.ofNat 64 j) = true ∧
      c.authority.readable ((imageAddress sha c.cpu.rip .add +
      BitVec.ofNat 64 Crypto.BlsFpAdd.StandardImage.x86ModulusOffset) + BitVec.ofNat 64 j) :=
    fun j fits => pool_byte_access c .add j fits
  have readOut (j : Nat) (fits : j < 48) : canonical (entry.regs.get .rdx + BitVec.ofNat 64 j) = true ∧
      c.authority.readable (entry.regs.get .rdx + BitVec.ofNat 64 j) := by
    rw [d]
    exact preliminary_bytes c site op j fits
  have grants : EntryGrants (imageAddress sha c.cpu.rip .add) c.authority entry :=
    ⟨(placed.code .add).code, win.left, win.right, constants, win.writes, readOut, win.link⟩
  obtain ⟨events, path⟩ := entry_path pc (placed.image .add) ready.live (placed.code .add) grants
  obtain ⟨memory, live, returns, stack, status⟩ := entry_serial entry ready.live boundary
  have numeric := Crypto.BlsFpAdd.residues_reference _ _ left right
  rw [Crypto.BlsFpAdd.reference, ofLE_words, ofLE_words] at numeric
  have valid : (Crypto.BlsFp2Mul.fieldRegion (entry.regs.get .rdx)).Valid := by rw [d]; exact result_field c site
  have stored : FieldWrite (byteView entry.mem) (byteView (execute fullCode entry).mem)
      (entry.regs.get .rdx) (Crypto.BlsFpAdd.addResidues (memoryWords entry (srcA entry)) (memoryWords entry (srcB entry))) := by
    rw [memory]
    exact written_twice _ _ _ _ valid
  exact ⟨events, add_family path, ⟨⟨_, stored, numeric, status, stack, returns, live⟩⟩,
    add_keeps entry ready.live, path⟩

end Add

section Sub
open Crypto.BlsFpSub.X86_64.Standard

private theorem subtract_keeps (s : Cpu) (live : s.ms = none) :
    CapturedRegisters s (execute fullCode s) := by
  let core := execute entryMoves s
  have running : core.ms = none := (prefix_effect s live).2.2.2.2.2.1
  have body (r : GPR) (outside : r ∉ clobbers) :
      (execute Crypto.BlsFpSub.X86_64.Standard.body core).regs.get r = core.regs.get r := by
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

theorem run_subtract {sha : Bool} {base : Val} (c : Invocation sha base) {curr : Cpu} (site : Site)
    (op : site.op = .subtract) (ptrs : Pointers c.cpu curr) (ready : CallReady sha site c.cpu curr)
    (placed : Placed sha c.cpu (actualEntry sha site c.cpu curr) c.authority)
    (pool : PoolReady sha c.cpu (actualEntry sha site c.cpu curr))
    (left : (memoryWords (actualEntry sha site c.cpu curr) (srcA (actualEntry sha site c.cpu curr))).value < modulus)
    (right : (memoryWords (actualEntry sha site c.cpu curr) (srcB (actualEntry sha site c.cpu curr))).value < modulus) :
    let entry := actualEntry sha site c.cpu curr
    let out := execute (leafCode sha .subtract) entry
    ∃ events, Path sha c.cpu c.authority entry events out ∧
      Nonempty (ScalarResult sha .subtract entry out) ∧ CapturedRegisters entry out ∧
      LeafObservation sha .subtract c.cpu c.authority entry events := by
  let entry := actualEntry sha site c.cpu curr
  have pc : entry.rip = imageAddress sha c.cpu.rip .sub := by
    have h := ready.callee
    rw [op] at h
    exact h
  have d := ready.destination.trans (ptrs.resolve site.arguments.result)
  have win := leaf_windows c site ptrs ready
  obtain ⟨dst, lhs, rhs, sp, mem, active, codePC⟩ := prefix_effect entry ready.live
  have table : modulusAddress (execute entryMoves entry).rip =
      (poolRegion sha c.cpu .subtract).base := by
    rw [modulusAddress, codePC, pc]
    simp only [poolRegion, BitVec.add_assoc, ← BitVec.ofNat_add]
    rfl
  have boundary : Boundary (execute entryMoves entry) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [table]; unfold memoryWords; rw [mem]; exact pool.words .subtract
    · intro i j
      rw [table, dst, d, BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [← op]
      refine pool_distance c site _ ?_
      simp only [op, poolRegion]
      have := i.isLt
      have := j.isLt
      omega
    · simpa only [sp, dst, dest] using win.linkOutside
    · simpa only [sp, mem] using win.returnOK
  have constants : ∀ j < 48, canonical ((imageAddress sha c.cpu.rip .sub +
      BitVec.ofNat 64 Crypto.BlsFpSub.StandardImage.x86ModulusOffset) + BitVec.ofNat 64 j) = true ∧
      c.authority.readable ((imageAddress sha c.cpu.rip .sub +
      BitVec.ofNat 64 Crypto.BlsFpSub.StandardImage.x86ModulusOffset) + BitVec.ofNat 64 j) :=
    fun j fits => pool_byte_access c .subtract j fits
  have grants : EntryGrants (imageAddress sha c.cpu.rip .sub) c.authority entry :=
    ⟨(placed.code .sub).code, win.left, win.right, constants, win.writes, win.link⟩
  obtain ⟨events, path⟩ := entry_path pc (placed.image .sub) ready.live (placed.code .sub) grants
  obtain ⟨memory, live, returns, stack, status⟩ := entry_serial entry ready.live boundary
  have numeric := Crypto.BlsFpSub.residues_reference _ _ left right
  rw [Crypto.BlsFpSub.reference, ofLE_words, ofLE_words] at numeric
  have valid : (Crypto.BlsFp2Mul.fieldRegion (entry.regs.get .rdx)).Valid := by rw [d]; exact result_field c site
  have stored : FieldWrite (byteView entry.mem) (byteView (execute fullCode entry).mem)
      (entry.regs.get .rdx) (Crypto.BlsFpSub.subtractResidues (memoryWords entry (srcA entry)) (memoryWords entry (srcB entry))) := by
    rw [memory]
    exact FieldWrite.of_store _ _ _ valid
  exact ⟨events, sub_family path, ⟨⟨_, stored, numeric, status, stack, returns, live⟩⟩,
    subtract_keeps entry ready.live, path⟩

end Sub

end Crypto.BlsFp2MulStandard.X86_64
