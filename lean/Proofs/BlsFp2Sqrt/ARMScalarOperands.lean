import Proofs.BlsFp2Sqrt.ARMGeometry
import Proofs.BlsFp2Sqrt.ARMScalar
import Proofs.BlsFp2Square.ARMWindows

namespace Crypto.BlsFp2Sqrt.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFpSub.ARM64 (Reads Writes)
open Crypto.BlsFpMul.ARM64 (TableReads)
open Crypto.BlsFp2Mul (fieldValue fieldRegion read_field_agree)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256 (regionSlice_inside)

def modulusGrant {base : Address} (c : Invocation base) {s : State} (ctx : Context base c.cpu s)
    (off bytes : Nat) (fits : off + bytes ≤ 56) :
    s.mem.canRead ((modulusArea base).base + BitVec.ofNat 64 off) bytes = true :=
  caller_region_read _ _ c.constantsValid.2.2.2.2 (fun p hit =>
    ctx.read p (c.readConstants p (.inr (.inr (.inr (.inr (.inl hit))))))) _ _ fits

theorem direct_modulus {base : Address} (c : Invocation base) {s : State} (ctx : Context base c.cpu s) :
    readWords s.mem (directPool base).base = modulusWords := by
  rw [← c.directModulus]
  exact read_field_agree _ c.directValid (fun p hit => ctx.constants p (.inr (.inr (.inr (.inr (.inr hit))))))

theorem modulus_value {base : Address} (c : Invocation base) {s : State} (ctx : Context base c.cpu s) :
    readWords s.mem (modulusArea base).base = modulusWords := by
  rw [← c.modulusValue]
  apply read_field_agree
  · have bound := c.constantsValid.2.2.2.2
    change (modulusArea base).base.toNat + 56 ≤ 2 ^ 64 at bound
    change (modulusArea base).base.toNat + 48 ≤ 2 ^ 64
    omega
  · intro p hit
    apply ctx.constants p
    refine .inr (.inr (.inr (.inr (.inl ?_))))
    change (modulusArea base).base.toNat ≤ p.toNat ∧ p.toNat < (modulusArea base).base.toNat + 48 at hit
    change (modulusArea base).base.toNat ≤ p.toNat ∧ p.toNat < (modulusArea base).base.toNat + 56
    exact ⟨hit.1, by have := hit.2; omega⟩

theorem modulus_inverse {base : Address} (c : Invocation base) {s : State} (ctx : Context base c.cpu s) :
    s.mem.read64 ((modulusArea base).base + 48#64) = BitVec.ofNat 64 BlsFpMul.negInverse := by
  rw [← c.inverseValue]
  apply read64_eq_of_cells
  intro i
  apply ctx.constants _
  refine .inr (.inr (.inr (.inr (.inl ?_))))
  rw [BitVec.add_assoc, ← show BitVec.ofNat 64 48 = 48#64 by rfl, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ c.constantsValid.2.2.2.2 _ (by have := i.isLt; change 48 + i.val < 56; omega)

structure Readable (base : Address) (origin now : State) (p : Address) : Prop where
  valid : (fieldRegion p).Valid
  read : Reads now.mem p
  separate : (childArea origin).Disjoint (fieldRegion p)

theorem operand_readable {base : Address} (c : Invocation base) {s : State}
    (ctx : Context base c.cpu s) (op : Pointer) :
    Readable base c.cpu s (op.address base c.cpu) := by
  have area : fieldRegion (op.address base c.cpu) = operandArea base c.cpu op := by
    cases op <;> rfl
  refine ⟨area.symm ▸ operand_valid c op, ?_, ?_⟩
  · intro i
    rw [← operand_address]
    exact caller_region_read _ _ (operand_valid c op) (operand_read c ctx op) _ _ (by
      have bound := i.isLt
      have bytes : (operandArea base c.cpu op).bytes = 48 := by cases op <;> rfl
      rw [bytes]
      omega)
  · rw [area]
    cases op with
    | input i =>
      intro p ⟨child, input⟩
      exact c.stackInput p ⟨regionSlice_inside _ _ _ (frame_valid c)
        (by change 0 + 1040 ≤ 1328; decide) p child, coefficient_inside c i input⟩
    | work i => exact child_slot_disjoint c i
    | sqrtExponent =>
      intro p ⟨child, const⟩
      exact c.constantsDisjoint p (.inr (regionSlice_inside _ _ _ (frame_valid c)
        (by change 0 + 1040 ≤ 1328; decide) p child)) (.inl const)

theorem half_readable {base : Address} (c : Invocation base) {s : State}
    (ctx : Context base c.cpu s) : Readable base c.cpu s (halfArea base).base := by
  refine ⟨c.constantsValid.2.1, ?_, ?_⟩
  · intro i
    exact caller_region_read _ _ c.constantsValid.2.1
      (fun p hit => ctx.read p (c.readConstants p (.inr (.inl hit)))) _ _ (by
        have := i.isLt; change i.val * 8 + 8 ≤ 48; omega)
  · intro p ⟨child, half⟩
    exact c.constantsDisjoint p (.inr (regionSlice_inside _ _ _ (frame_valid c)
      (by change 0 + 1040 ≤ 1328; decide) p child)) (.inr (.inl half))

theorem slot_writes {base : Address} (c : Invocation base) {s : State} (ctx : Context base c.cpu s)
    (i : Fin 4) : Writes s.mem (slot c.cpu i).base := by
  intro limb
  exact caller_region_write _ _ (slot_valid c i) (work_write c ctx i) _ _ (by
    have := limb.isLt; change limb.val * 8 + 8 ≤ 48; omega)

private theorem table_reads {m : Arm64.Memory} {p : Address} (r : Reads m p) : TableReads m p := by
  have first : m.canRead (p + 0#64) 8 = true := r 0
  rw [BitVec.add_zero] at first
  exact ⟨first, r 1, r 2, r 3, r 4, r 5⟩

theorem addition_operands {base : Address} (c : Invocation base) {s : State}
    (ctx : Context base c.cpu s) (pc : s.pc = addAt base) (i : Fin 4)
    (dest : s.readReg64 .x2 = (slot c.cpu i).base)
    (left : Readable base c.cpu s (s.readReg64 .x0)) (right : Readable base c.cpu s (s.readReg64 .x1))
    (leftReduced : fieldValue s.mem (s.readReg64 .x0) < modulus)
    (rightReduced : fieldValue s.mem (s.readReg64 .x1) < modulus) :
    BlsFpAdd.ARM64.Standard.Operands (runDecoded BlsFpAdd.ARM64.Standard.entryMoves s) := by
  obtain ⟨dst, lhs, rhs, _, mem, _, _, shifted⟩ := BlsFpAdd.ARM64.Standard.prefix_effect s
  have poolEq : BlsFpAdd.ARM64.Standard.constantAddr (runDecoded BlsFpAdd.ARM64.Standard.entryMoves s) = (directPool base).base := by
    rw [BlsFpAdd.ARM64.Standard.constantAddr, shifted, pc]
    unfold directPool BlsFpAdd.ARM64.Standard.modulusRegion
    simp only [BitVec.add_assoc]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem, lhs]; exact left.read
  · rw [mem, rhs]; exact right.read
  · rw [mem, poolEq]
    intro j
    exact caller_region_read _ _ c.directValid
      (fun p hit => ctx.read p (c.readConstants p (.inr (.inr (.inr (.inr (.inr hit))))))) _ _
      (by have := j.isLt; change j.val * 8 + 8 ≤ 48; omega)
  · rw [mem, poolEq]; exact direct_modulus c ctx
  · rw [mem, dst, dest]; exact slot_writes c ctx i
  · rw [mem, lhs]; exact leftReduced
  · rw [mem, rhs]; exact rightReduced

theorem multiply_operands {base : Address} (c : Invocation base) {s : State}
    (ctx : Context base c.cpu s) (pc : s.pc = mulAt base) (i : Fin 4)
    (held : Pointers base c.cpu s) (dest : s.readReg64 .x2 = (slot c.cpu i).base)
    (left : Readable base c.cpu s (s.readReg64 .x0)) (right : Readable base c.cpu s (s.readReg64 .x1))
    (canonical : fieldValue s.mem (s.readReg64 .x1) < modulus) : BlsFpMul.ARM64.StagedOperands s := by
  have table : BlsFpMul.ARM64.stagedTableAddress s = (modulusArea base).base := by
    unfold BlsFpMul.ARM64.stagedTableAddress modulusArea BlsFpMul.ARM64.StandardCall.modulusRegion
    rw [pc]
  have spill : (nestedFrame s 32).Valid := nested_frame_valid c held 32 (by decide)
  have inside (p : Address) (member : (nestedFrame s 32).Contains p) : (childArea c.cpu).Contains p :=
    nested_frame_inside c held 32 (by decide) p member
  have frameGrant (p : Address) (member : (nestedFrame s 32).Contains p) : (frame c.cpu).Contains p :=
    regionSlice_inside _ _ _ (frame_valid c) (by change 0 + 1040 ≤ 1328; decide) p (inside p member)
  have sep (p : Address) (area : Readable base c.cpu s p) :
      (nestedFrame s 32).Disjoint (fieldRegion p) :=
    fun a hit => area.separate a ⟨inside a hit.1, hit.2⟩
  have stackAddress : (nestedFrame s 32).base = BlsFpMul.ARM64.frameAddress s := rfl
  refine ⟨table_reads left.read, ?_, canonical, ?_, ?_, table.symm ▸ modulus_inverse c ctx,
    table.symm ▸ modulus_value c ctx, dest.symm ▸ slot_writes c ctx i, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro off member
    simp only [BlsFpMul.ARM64.offsets, List.mem_cons, List.not_mem_nil, or_false] at member
    obtain rfl | rfl | rfl | rfl | rfl | rfl := member
    exacts [right.read 0, right.read 1, right.read 2, right.read 3, right.read 4, right.read 5]
  · rw [table]
    apply table_reads
    intro j
    exact modulusGrant c ctx _ _ (by have := j.isLt; change j.val * 8 + 8 ≤ 56; omega)
  · rw [table]
    exact modulusGrant c ctx 48 8 (by decide)
  · change (s.sp - 32#64) &&& 15#64 = 0#64
    rw [held.work, work_base, BitVec.sub_sub]
    exact Crypto.BlsFpToBytes.ARM64.stack_aligned_sub _ 320#64 (eq_of_beq c.alignedSP) (by decide)
  · intro j
    rw [← stackAddress]
    exact caller_region_read _ _ spill (fun p h => ctx.read p (c.readStack p (frameGrant p h))) _ _
      (by have := j.isLt; change 8 * j.val + 8 ≤ 32; omega)
  · intro j
    rw [← stackAddress]
    exact caller_region_write _ _ spill (fun p h => ctx.write p (c.writeStack p (frameGrant p h))) _ _
      (by have := j.isLt; change 8 * j.val + 8 ≤ 32; omega)
  · exact BlsFp2Square.ARM64.local_apart _ _ spill left.valid (sep _ left)
  · exact BlsFp2Square.ARM64.local_apart _ _ spill right.valid (sep _ right)
  · rw [table]
    exact BlsFp2Square.ARM64.local_apart _ (modulusArea base) spill c.constantsValid.2.2.2.2
      (fun p hit => c.constantsDisjoint p (.inr (frameGrant p hit.1)) (.inr (.inr (.inr (.inr (.inl hit.2))))))
  · rw [dest]
    exact BlsFp2Square.ARM64.local_apart _ _ (slot_valid c i) spill
      (fun p hit => child_slot_disjoint c i p ⟨inside p hit.2, hit.1⟩)

end Crypto.BlsFp2Sqrt.ARM64
