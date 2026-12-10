import Proofs.BlsFp2SignBit.ARMStandardBorrow

namespace Crypto.BlsFp2SignBit.ARM64.StandardCall

open Arm64 (State Instr)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution Operation)
open Crypto.Poly1305.ARM64 (localInstruction extraScalar)
open Crypto.ChaCha20.ARM64 (execute)

private theorem cell_outside (m : Arm64.Memory) (size : Arm64.MemWidth) (a p w : Word)
    (outside : ∀ i, i < size.bytes → p ≠ a + BitVec.ofNat 64 i) :
    (m.writeSized size a w).cells p = m.cells p := by
  have distance : size.bytes ≤ (p - a).toNat := by
    by_contra before
    have hi := Nat.lt_of_not_ge before
    exact outside _ hi (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel])
  cases size
  case B8 =>
    have at0 : p ≠ a := by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using outside 0 (by decide)
    simp [Arm64.Memory.writeSized, Arm64.Memory.write8, at0]
  case H16 =>
    have at0 : p ≠ a := by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using outside 0 (by decide)
    have at1 : p ≠ a + 1#64 := outside 1 (by decide)
    simp [Arm64.Memory.writeSized, Arm64.Memory.write16, Arm64.Memory.write8, at0, at1]
  case W32 => exact write32_cells_outside m a p _ distance
  case X64 => exact write64_cells_outside m a p w distance

private theorem single_store (s : State) (size : Arm64.MemWidth) (src : Arm64.Reg)
    (address : Arm64.AddrMode) (p : Word)
    (outside : ∀ i, i < size.bytes → p ≠ (Arm64.evalAddrMode s address).1 + BitVec.ofNat 64 i) :
    (Arm64.execStr size src address s).mem.cells p = s.mem.cells p := by
  simp only [Arm64.execStr]
  repeat' split
  all_goals first | rfl | exact cell_outside _ _ _ _ _ outside

private theorem pair_store (s : State) (width : Arm64.Width) (r₁ r₂ : Arm64.Reg)
    (address : Arm64.AddrMode) (p : Word)
    (first : ∀ i, i < (pairSize width false).bytes → p ≠ (Arm64.evalAddrMode s address).1 + BitVec.ofNat 64 i)
    (second : ∀ i, i < (pairSize width false).bytes →
      p ≠ (Arm64.evalAddrMode s address).1 + pairStep width false + BitVec.ofNat 64 i) :
    (Arm64.execStp width r₁ r₂ address s).mem.cells p = s.mem.cells p := by
  cases width <;> simp only [Arm64.execStp]
  all_goals repeat' split
  all_goals first | rfl | exact (cell_outside _ _ _ _ _ second).trans (cell_outside _ _ _ _ _ first)

private theorem local_outside (s : State) (i : Instr) (allowed : localInstruction i = true)
    (p : Word) (outside : ¬(observedAccessEvent (instructionObservation i s)).writes p) :
    (execute i s).mem.cells p = s.mem.cells p := by
  cases i <;> simp only [localInstruction, permittedInstruction, extraScalar, Bool.or_self, Bool.false_eq_true] at allowed
  case str size src address =>
    apply single_store
    intro off fit hit
    apply outside
    exact ⟨⟨true, (Arm64.evalAddrMode s address).1, size.bytes⟩, by simp [instructionObservation, dataAccesses], rfl, off, fit, hit⟩
  case stp width r₁ r₂ address =>
    apply pair_store
    · intro off fit hit
      apply outside
      exact ⟨⟨true, (Arm64.evalAddrMode s address).1, (pairSize width false).bytes⟩,
        by cases width <;> simp [instructionObservation, dataAccesses, pairSize, pairStep], rfl, off, fit, hit⟩
    · intro off fit hit
      apply outside
      exact ⟨⟨true, (Arm64.evalAddrMode s address).1 + pairStep width false, (pairSize width false).bytes⟩,
        by cases width <;> simp [instructionObservation, dataAccesses, pairSize, pairStep], rfl, off, fit, hit⟩
  all_goals simp only [execute, Arm64.execInstWithSvc, Arm64.execLdr, Arm64.execLdp, Arm64.execAddSubImm,
    Arm64.execLogicalImm, Arm64.execMoveWide, Arm64.execBitfield, Arm64.execLogicalShift,
    Arm64.execAddSubShift, Arm64.execAddSubExt, Arm64.execDataProc1, Arm64.execAddSubCarry,
    Arm64.execDataProc3, Arm64.execCondSelect]
  all_goals repeat' split
  all_goals rfl

theorem keeps_outside {Image : Type} {imageAt : Image → Arm64.Program} {s t : State}
    {events : List InstructionObservation} (path : LinkedExecution imageAt s events t) (p : Word)
    (outside : ∀ e ∈ events, ¬(observedAccessEvent e).writes p) : t.mem.cells p = s.mem.cells p := by
  induction path with
  | nil => rfl
  | @step before out op image seen allowed live site fetch tail ih =>
    have unchanged : (execute op before).mem.cells p = before.mem.cells p := by
      cases allowed with
      | localStep ok => exact local_outside _ _ ok p (outside _ List.mem_cons_self)
      | call => rfl
      | pure effect => rw [effect.keepsMemory]
    exact (ih (fun e h => outside e (List.mem_cons_of_mem _ h))).trans unchanged

end Crypto.BlsFp2SignBit.ARM64.StandardCall
