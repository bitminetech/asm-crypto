import Proofs.Ed25519PointEncode.ARM64NativePath

namespace Crypto.Ed25519.PointEncode.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (Operation)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (LinkedOperation localInstruction extraScalar)
open Crypto.Poly1305 (Word)

private theorem store_outside (m : Arm64.Memory) (p a : Word) (w : Arm64.MemWidth) (v : Word)
    (away : ∀ i < w.bytes, a + BitVec.ofNat 64 i ≠ p) :
    (m.writeSized w a v).cells p = m.cells p := by
  have delta : w.bytes ≤ (p - a).toNat := by
    by_contra! small
    exact away (p - a).toNat small (address_reconstruct a p)
  cases w
  case B8 =>
    exact cells_write8_outside _ _ _ _ (fun h => away 0 (by decide) (by simpa using h.symm))
  case H16 =>
    simp only [Arm64.Memory.writeSized, Arm64.Memory.write16]
    rw [cells_write8_outside, cells_write8_outside]
    · intro h; exact away 0 (by decide) (by simpa using h.symm)
    · intro h; exact away 1 (by decide) h.symm
  case W32 => exact write32_cells_outside _ _ _ _ delta
  case X64 => exact write64_cells_outside _ _ _ _ delta

private def WritesInside (sc : BorrowScope) (op : Arm64.Instr) (s : Arm64.State) : Prop :=
  ∀ a ∈ dataAccesses op s, a.write = true →
    ∀ i < a.bytes, sc.exclusive (a.address + BitVec.ofNat 64 i)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 5500000 in
private theorem operation_frame (sc : BorrowScope) (op : Arm64.Instr) (s : Arm64.State)
    (allowed : LinkedOperation op) (bounded : WritesInside sc op s) (p : Word) (outside : ¬sc.exclusive p) :
    (execute op s).mem.cells p = s.mem.cells p := by
  cases allowed with
  | call => rfl
  | localStep localOp =>
    have pure (i : Arm64.Instr) (free : memoryFreeInstruction i = true) :
        (execute i s).mem.cells p = s.mem.cells p := by
      have same := congrArg Arm64.State.mem (memory_free_setMem i free s s.mem)
      simpa only [locality_setMem_self, locality_mem_setMem] using congrArg (fun m : Arm64.Memory => m.cells p) same
    have avoid {a : Word} {n : Nat} {i : Arm64.Instr}
        (inside : WritesInside sc i s) (used : (⟨true, a, n⟩ : DataAccess) ∈ dataAccesses i s) :
        ∀ j < n, a + BitVec.ofNat 64 j ≠ p := by
      intro j hj eq
      apply outside
      rw [← eq]
      exact inside _ used rfl j hj
    cases op
    case str size src addr =>
      have blocked := avoid bounded (show (⟨true, (Arm64.evalAddrMode s addr).1, size.bytes⟩ : DataAccess) ∈ _
        from by simp [dataAccesses])
      simp only [execute, Arm64.execInstWithSvc, Arm64.execStr]
      repeat' split
      all_goals simp only [locality_mem_status, locality_mem_writeReg64, locality_mem_setMem, mem_advance]
      all_goals first | rfl | exact store_outside _ _ _ _ _ blocked
    case stp w srcA srcB addr =>
      have first := avoid bounded (locality_stp_first_member w srcA srcB addr s)
      have second := avoid bounded (locality_stp_second_member w srcA srcB addr s)
      cases w <;> simp only [execute, Arm64.execInstWithSvc, Arm64.execStp,
        pairSize, pairStep, Bool.false_eq_true, if_false, if_true] at first second ⊢
      all_goals repeat' split
      all_goals simp only [locality_mem_status, locality_mem_writeReg64, locality_mem_setMem, mem_advance]
      all_goals first | rfl | exact (store_outside _ _ _ _ _ second).trans (store_outside _ _ _ _ _ first)
    case ldr =>
      simp only [execute, Arm64.execInstWithSvc, Arm64.execLdr]
      repeat' split
      all_goals simp only [locality_mem_status, locality_mem_writeReg64, locality_mem_writeReg, mem_advance]
    case ldp =>
      simp only [execute, Arm64.execInstWithSvc, Arm64.execLdp]
      repeat' split
      all_goals simp only [locality_mem_status, locality_mem_writeReg64, locality_mem_writeReg, mem_advance]
    case addSubCarry =>
      simp only [execute, Arm64.execInstWithSvc, Arm64.execAddSubCarry]
      repeat' split
      all_goals simp [Arm64.State.writeReg]
    case dataProc3 =>
      simp only [execute, Arm64.execInstWithSvc, Arm64.execDataProc3]
      repeat' split
      all_goals simp [Arm64.State.writeReg]
    case condSelect =>
      simp only [execute, Arm64.execInstWithSvc, Arm64.execCondSelect]
      repeat' split
      all_goals simp [Arm64.State.writeReg]
    all_goals first | exact pure _ rfl | simp [localInstruction, permittedInstruction, extraScalar] at localOp

theorem NativePath.keepsCells {base : Word} {scope : BorrowScope}
    {env : BorrowEnvironment scope (fun _ => True)} {tick : Nat} {s out : State}
    {seen : List InstructionObservation} (run : NativePath base env tick s seen out)
    (writeRegion : Word → Prop)
    (writes : ∀ ev ∈ seen, ∀ p, (observedAccessEvent ev).writes p → writeRegion p)
    (p : Word) (held : scope.protected p) (outside : ¬writeRegion p) :
    out.mem.cells p = s.mem.cells p := by
  induction run with
  | nil => rfl
  | @step tick before after op program events _ form _ _ _ _ _ _ ih =>
    let advanced := env.advance tick before
    let footprint : BorrowScope := ⟨fun _ => False, writeRegion⟩
    have bounded : WritesInside footprint op advanced := by
      intro a present mark i fits
      exact writes _ List.mem_cons_self _ ⟨a, present, mark, i, fits, rfl⟩
    have localFrame : (execute op advanced).mem.cells p = advanced.mem.cells p := by
      cases form with
      | localStep permitted => exact operation_frame footprint op advanced (.localStep permitted) bounded p outside
      | call => rfl
      | pure effect => rw [effect.keepsMemory]
    have environment := env.cells tick before trivial p held
    exact (ih (fun ev found => writes ev (List.mem_cons_of_mem _ found))).trans (localFrame.trans environment.symm)

theorem NativePath.keepsAccess {base : Word} {scope : BorrowScope}
    {env : BorrowEnvironment scope (fun _ => True)} {tick : Nat} {s out : State}
    {seen : List InstructionObservation} (run : NativePath base env tick s seen out)
    (p : Word) (owned : scope.protected p) :
    (s.mem.canRead p 1 = true → out.mem.canRead p 1 = true) ∧ out.mem.canWrite p 1 = s.mem.canWrite p 1 := by
  induction run with
  | nil => exact ⟨id, rfl⟩
  | @step t before after op program events _ form _ _ _ _ _ _ ih =>
    let advanced := env.advance t before
    have cells : CellsOnRange advanced.mem before.mem p 1 := by
      intro j small
      have zero : j = 0 := by omega
      subst j
      simpa only [BitVec.add_zero] using (env.cells t before trivial p owned).symm
    have read := canRead_cells_eq _ _ _ _ cells
    have write := canWrite_cells_eq _ _ _ _ cells
    have localRead (granted : advanced.mem.canRead p 1 = true) :
        (execute op advanced).mem.canRead p 1 = true := by
      cases form with
      | localStep allowed => exact Crypto.Poly1305.ARM64.local_keeps_read _ allowed _ _ _ granted
      | call => exact granted
      | pure effect => simpa only [effect.keepsMemory] using granted
    have localWrite : (execute op advanced).mem.canWrite p 1 = advanced.mem.canWrite p 1 := by
      cases form with
      | localStep allowed =>
        unfold Arm64.Memory.canWrite
        simp only [Arm64.Memory.allPerm]
        have permissions : (execute op advanced).mem.perm p = advanced.mem.perm p :=
          Crypto.Poly1305.ARM64.local_permissions _ allowed advanced p
        rw [permissions]
      | call => rfl
      | pure effect => rw [effect.keepsMemory]
    exact ⟨fun granted => ih.1 (localRead (read.trans granted)), ih.2.trans (localWrite.trans write)⟩

end Crypto.Ed25519.PointEncode.ARM64
