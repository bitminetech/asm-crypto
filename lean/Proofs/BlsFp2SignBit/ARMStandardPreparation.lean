import Proofs.BlsFp2SignBit.ARMStandardComponentRun
import Proofs.BlsFp2SignBit.ARMStandardRead

namespace Crypto.BlsFp2SignBit.ARM64.StandardCall

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.BlsFpNeg.ARM64 (readWords)

variable {base : Word} {c : Invocation base} {u : State} {seen : List InstructionObservation}

structure CallRegisters (c : Invocation base) (upper : Bool) (actual : State) : Prop where
  pc : actual.pc = signBase base
  sp : actual.sp = c.cpu.sp - 112#64
  link : actual.readReg64 .lr = base + (if upper then 60#64 else 48#64)
  source : actual.readReg64 .x0 = (coefficient c.cpu upper).base
  result : actual.readReg64 .x1 = (signSlot c.cpu upper).base

private theorem shared_cell (path : LinkedExecution (imageAt base) c.cpu seen u) (p : Word)
    (shared : (scope base c.cpu).shared p) : u.mem.cells p = c.cpu.mem.cells p := by
  apply keeps_outside path p
  intro e active writes
  exact c.separated p ((path.borrowed_accesses c.permissions e active).2.1 p writes) shared

private theorem shared_word (path : LinkedExecution (imageAt base) c.cpu seen u)
    (r : Region) (valid : r.Valid) (shared : ∀ p, r.Contains p → (scope base c.cpu).shared p)
    (off : Nat) (fits : off + 8 ≤ r.bytes) : u.mem.read64 (r.base + BitVec.ofNat 64 off) =
      c.cpu.mem.read64 (r.base + BitVec.ofNat 64 off) := by
  apply read64_eq_of_cells
  intro byte
  apply shared_cell path
  apply shared
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ valid _ (by have := byte.isLt; omega)

private theorem shared_words (path : LinkedExecution (imageAt base) c.cpu seen u)
    (r : Region) (valid : r.Valid) (shared : ∀ p, r.Contains p → (scope base c.cpu).shared p)
    (fits : 48 ≤ r.bytes) : readWords u.mem r.base = readWords c.cpu.mem r.base := by
  have first : u.mem.read64 r.base = c.cpu.mem.read64 r.base := by
    have h := shared_word path r valid shared 0 (by omega)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
    exact h
  have w8 : u.mem.read64 (r.base + (8 : Word)) = c.cpu.mem.read64 (r.base + (8 : Word)) :=
    shared_word path r valid shared 8 (by omega)
  have w16 : u.mem.read64 (r.base + (16 : Word)) = c.cpu.mem.read64 (r.base + (16 : Word)) :=
    shared_word path r valid shared 16 (by omega)
  have w24 : u.mem.read64 (r.base + (24 : Word)) = c.cpu.mem.read64 (r.base + (24 : Word)) :=
    shared_word path r valid shared 24 (by omega)
  have w32 : u.mem.read64 (r.base + (32 : Word)) = c.cpu.mem.read64 (r.base + (32 : Word)) :=
    shared_word path r valid shared 32 (by omega)
  have w40 : u.mem.read64 (r.base + (40 : Word)) = c.cpu.mem.read64 (r.base + (40 : Word)) :=
    shared_word path r valid shared 40 (by omega)
  unfold readWords
  rw [first, w8, w16, w24, w32, w40]

theorem coefficient_borrow (c : Invocation base) (upper : Bool) :
    (coefficient c.cpu upper).Valid ∧ (∀ p, (coefficient c.cpu upper).Contains p → (inputRegion c.cpu).Contains p) := by
  unfold coefficient
  have fits : (if upper then 48 else 0) + coefficientBytes ≤ (inputRegion c.cpu).bytes := by
    cases upper <;> simp [coefficientBytes, inputRegion]
  exact ⟨slice_valid c.inputValid (by decide) fits, slice_subset c.inputValid (by decide) fits⟩

theorem coefficient_held (path : LinkedExecution (imageAt base) c.cpu seen u) (upper : Bool) :
    readWords u.mem (coefficient c.cpu upper).base = readWords c.cpu.mem (coefficient c.cpu upper).base := by
  have pin := coefficient_borrow c upper
  apply shared_words path _ pin.1 (fun p h => .inr (.inr (.inr (.inr (.inr (.inl (pin.2 p h)))))))
  change 48 ≤ 48
  decide

theorem component_ready (path : LinkedExecution (imageAt base) c.cpu seen u) (live : u.status = .Running)
    {upper : Bool} (regs : CallRegisters c upper u) : ChildPoint c upper u := by
  have borrow := coefficient_borrow c upper
  have pool : ∀ p, (constantPool base).Contains p → (scope base c.cpu).shared p :=
    fun _ h => .inr (.inr (.inr (.inr (.inl h))))
  refine ⟨live, regs.pc, regs.sp, regs.link, regs.source, regs.result,
    path.keeps_code c.signLoaded, path.keeps_code c.canonicalLoaded, path.keeps_code c.multiplyLoaded,
    path.keeps_permissions, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p h
    exact keeps_readable path p 1 (c.readInput p (borrow.2 p h))
  · exact fun p h => keeps_readable path p 1 (c.readPool p h)
  · exact fun p h => keeps_readable path p 1 (c.readChildPool p h)
  · exact fun p h => keeps_readable path p 1 (c.readStack p h)
  · intro p h
    rw [keeps_writable path]
    exact c.writeStack p h
  · rw [shared_words path _ borrow.1 (fun p h => .inr (.inr (.inr (.inr (.inr (.inl (borrow.2 p h)))))))
      (by change 48 ≤ 48; decide)]
    cases upper
    · exact c.lowCanonical
    · exact c.highCanonical
  · rw [shared_words path _ c.poolValid pool (by change 48 ≤ 56; decide)]
    exact c.modulusMatch
  · have stable := shared_word path _ c.poolValid pool 48 (by change 48 + 8 ≤ 56; decide)
    exact stable.trans c.inverseMatch
  · have pool : ∀ p, (childPool base).Contains p → (scope base c.cpu).shared p := fun _ h => .inr (.inr (.inr (.inr (.inr (.inr h)))))
    rw [shared_words path _ c.childPoolValid pool (by change 48 ≤ 56; decide)]
    exact c.childModulusMatch
  · have pool : ∀ p, (childPool base).Contains p → (scope base c.cpu).shared p := fun _ h => .inr (.inr (.inr (.inr (.inr (.inr h)))))
    exact (shared_word path _ c.childPoolValid pool 48 (by change 48 + 8 ≤ 56; decide)).trans c.childInverseMatch

end Crypto.BlsFp2SignBit.ARM64.StandardCall
