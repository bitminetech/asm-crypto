import Proofs.BlsFp2Inverse.ARMStage
import Proofs.BlsFp2Square.ARMWindows
import Proofs.BlsFpMul.ARMStandardSerial

namespace Crypto.BlsFp2Inverse.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFpSub.ARM64 (Reads Writes)
open Crypto.BlsFpMul.ARM64 (TableReads)
open Crypto.BlsFp2Mul (fieldValue fieldRegion read_field_agree)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlice_subset)

def leafFirst (site : Site) : Slot := site.sources.headD (.temporary 0)
def leafSecond (site : Site) : Slot := site.sources[1]?.getD (.temporary 0)

theorem leaf_input (site : Site) : leafFirst site ∈ site.sources := by cases site <;> decide

theorem leaf_right (site : Site) (binary : site.operation = .multiply ∨ site.operation = .add) :
    leafSecond site ∈ site.sources := by
  cases site <;> simp only [Site.operation] at binary <;> first | decide | contradiction

theorem binary_registers {start current : State} (ptr : Pointers start current)
    (site : Site) (binary : site.operation = .multiply ∨ site.operation = .add) :
    let out := entered site current
    out.readReg64 .x2 = (site.destination.area (layout start)).base ∧
      out.readReg64 .x0 = ((leafFirst site).area (layout start)).base ∧
      out.readReg64 .x1 = ((leafSecond site).area (layout start)).base := by
  have dest := argument_address ptr site .x2 site.destination (tracked_destination site)
  have x1 := argument_address ptr site .x0 (leafFirst site) (tracked_source _ _ (leaf_input site))
  have x2 := argument_address ptr site .x1 (leafSecond site) (tracked_source _ _ (leaf_right site binary))
  cases site <;> simp only [Site.operation] at binary <;>
    first | (exact ⟨dest (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), x1 (List.Mem.head _),
      x2 (List.Mem.tail _ (List.Mem.head _))⟩) | contradiction

theorem negate_registers {start current : State} (ptr : Pointers start current) :
    (entered .imag current).readReg64 .x1 = ((Slot.output 48).area (layout start)).base ∧
      (entered .imag current).readReg64 .x0 = ((Slot.temporary 48).area (layout start)).base := by
  exact ⟨argument_address ptr .imag .x1 (.output 48) (by decide) (List.Mem.tail _ (List.Mem.head _)),
    argument_address ptr .imag .x0 (.temporary 48) (by decide) (List.Mem.head _)⟩

private theorem slot_bytes (l : Layout) (slot : Slot) : (slot.area l).bytes = 48 := by
  cases slot <;> rfl

theorem slot_reads {base : Address} {c : Invocation base} {s : State} (ctx : CallContext c s)
    (slot : Slot) (tracked : slot.tracked) : Reads s.mem (slot.area (layout c.cpu)).base := by
  have covers (p : Address) (h : (slot.area (layout c.cpu)).Contains p) : c.cpu.mem.canRead p 1 = true := by
    have held := slot_inside (valid_layout c) slot tracked p h
    cases slot
    · exact c.readInput p held
    · exact c.readStack p (temporary_inside c p held)
    · exact c.readOutput p held
  intro i
  exact caller_region_read _ _ (slot_valid (valid_layout c) slot tracked)
    (fun p h => ctx.read p (covers p h)) _ _ (by rw [slot_bytes]; have := i.isLt; omega)

theorem slot_writes {base : Address} {c : Invocation base} {s : State} (ctx : CallContext c s)
    (site : Site) : Writes s.mem (site.destination.area (layout c.cpu)).base := by
  have covers (p : Address) (h : (site.destination.area (layout c.cpu)).Contains p) :
      c.cpu.mem.canWrite p 1 = true := by
    have held := slot_inside (valid_layout c) site.destination (tracked_destination site) p h
    cases site
    · exact c.writeStack p (temporary_inside c p held)
    · exact c.writeStack p (temporary_inside c p held)
    · exact c.writeOutput p held
    · exact c.writeStack p (temporary_inside c p held)
    · exact c.writeOutput p held
    · exact c.writeStack p (temporary_inside c p held)
    · exact c.writeOutput p held
  intro i
  exact caller_region_write _ _ (slot_valid (valid_layout c) site.destination (tracked_destination site))
    (fun p h => ctx.write p (covers p h)) _ _ (by rw [slot_bytes]; have := i.isLt; omega)

def pool (base : Address) : Region := Crypto.BlsFpInverse.ARM64.Standard.modulusArea (inverseAt base)

private theorem pool_grant {base : Address} {c : Invocation base} {s : State} (ctx : CallContext c s)
    (off bytes : Nat) (fits : off + bytes ≤ 56) : s.mem.canRead ((pool base).base + BitVec.ofNat 64 off) bytes = true :=
  caller_region_read _ _ c.modulusValid (fun p hit => ctx.read p (c.readConstants p (.inl (.inr (.inr hit))))) _ _ fits

private theorem pool_value {base : Address} {c : Invocation base} {s : State} (ctx : CallContext c s) :
    readWords s.mem (pool base).base = modulusWords := by
  have valid : (fieldRegion (pool base).base).Valid := by
    have h := c.modulusValid
    change (pool base).base.toNat + 56 ≤ 2 ^ 64 at h
    change (pool base).base.toNat + 48 ≤ 2 ^ 64
    omega
  have same : readWords s.mem (pool base).base = readWords c.cpu.mem (pool base).base := by
    apply read_field_agree _ valid
    intro p hit
    apply ctx.const p
    left; right; right
    change (pool base).base.toNat ≤ p.toNat ∧ p.toNat < (pool base).base.toNat + 48 at hit
    change (pool base).base.toNat ≤ p.toNat ∧ p.toNat < (pool base).base.toNat + 56
    exact ⟨hit.1, by have := hit.2; omega⟩
  exact same.trans c.modulusValue

private theorem pool_inverse {base : Address} {c : Invocation base} {s : State} (ctx : CallContext c s) :
    s.mem.read64 ((pool base).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse := by
  have same : s.mem.read64 ((pool base).base + 48#64) =
      c.cpu.mem.read64 ((pool base).base + 48#64) := by
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro i
    apply ctx.const _ (.inl (.inr (.inr ?_)))
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 48 = 48#64 from rfl, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.modulusValid _ (by have := i.isLt; change 48 + i.val < 56; omega)
  exact same.trans c.inverseValue

private theorem retained_constants {base : Address} {c : Invocation base} {s : State}
    (ctx : CallContext c s) (r : Region) (shape : r.bytes = 48) (valid : r.Valid)
    (held : ∀ p, r.Contains p → constantsMember base p)
    (value : readWords c.cpu.mem r.base = modulusWords) :
    readWords s.mem r.base = modulusWords := by
  rw [← value]
  apply read_field_agree _
  · cases r
    cases shape
    exact valid
  · intro p hit
    apply ctx.const p
    apply held p
    cases r
    cases shape
    exact hit

theorem add_operands {base : Address} {c : Invocation base} {entry : State}
    (ctx : CallContext c entry) (pc : entry.pc = operationAt .add base)
    (dest : entry.readReg64 .x2 = ((Slot.output 0).area (layout c.cpu)).base)
    (left : entry.readReg64 .x0 = ((Slot.temporary 0).area (layout c.cpu)).base)
    (right : entry.readReg64 .x1 = ((Slot.temporary 48).area (layout c.cpu)).base)
    (low : fieldValue entry.mem (entry.readReg64 .x0) < modulus)
    (high : fieldValue entry.mem (entry.readReg64 .x1) < modulus) :
    let s := runDecoded Crypto.BlsFpAdd.ARM64.Standard.entryMoves entry
    Crypto.BlsFpAdd.ARM64.Standard.Operands s := by
  obtain ⟨dst, lhs, rhs, _, mem, _, _, shifted⟩ := Crypto.BlsFpAdd.ARM64.Standard.prefix_effect entry
  have poolEq : Crypto.BlsFpAdd.ARM64.Standard.constantAddr (runDecoded Crypto.BlsFpAdd.ARM64.Standard.entryMoves entry) = (addConstants base).base := by
    rw [Crypto.BlsFpAdd.ARM64.Standard.constantAddr, shifted, pc]
    unfold addConstants Crypto.BlsFpAdd.ARM64.Standard.modulusRegion
    simp only [BitVec.add_assoc]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem, lhs, left]; exact slot_reads ctx _ (by decide)
  · rw [mem, rhs, right]; exact slot_reads ctx _ (by decide)
  · rw [mem, poolEq]
    intro i
    exact caller_region_read _ _ c.addConstantsValid
      (fun p hit => ctx.read p (c.readConstants p (.inr (.inl hit)))) _ _
      (by have := i.isLt; change i.val * 8 + 8 ≤ 48; omega)
  · rw [mem, poolEq]
    exact retained_constants ctx _ rfl c.addConstantsValid (fun _ hit => .inr (.inl hit)) c.addConstantsValue
  · rw [mem, dst, dest]; exact slot_writes ctx .norm
  · rw [mem, lhs]; exact low
  · rw [mem, rhs]; exact high

theorem negate_operands {base : Address} {c : Invocation base} {entry : State}
    (ctx : CallContext c entry) (pc : entry.pc = operationAt .negate base)
    (dest : entry.readReg64 .x1 = ((Slot.output 48).area (layout c.cpu)).base)
    (input : entry.readReg64 .x0 = ((Slot.temporary 48).area (layout c.cpu)).base) :
    let s := runDecoded Crypto.BlsFpNeg.ARM64.Standard.entryMoves entry
    Crypto.BlsFpNeg.ARM64.Standard.Actual.Operands s := by
  obtain ⟨dst, src, _, mem, _, _, shifted⟩ := Crypto.BlsFpNeg.ARM64.Standard.prefix_effect entry
  have poolEq : Crypto.BlsFpNeg.ARM64.Standard.Actual.constantAddr (runDecoded Crypto.BlsFpNeg.ARM64.Standard.entryMoves entry) = (negateConstants base).base := by
    rw [Crypto.BlsFpNeg.ARM64.Standard.Actual.constantAddr, shifted, pc]
    unfold negateConstants
    simp only [BitVec.add_assoc]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem, src, input]; exact slot_reads ctx _ (by decide)
  · rw [mem, poolEq]
    intro i
    exact caller_region_read _ _ c.negateConstantsValid
      (fun p hit => ctx.read p (c.readConstants p (.inr (.inr hit)))) _ _
      (by have := i.isLt; change i.val * 8 + 8 ≤ 48; omega)
  · rw [mem, poolEq]
    exact retained_constants ctx _ rfl c.negateConstantsValid (fun _ hit => .inr (.inr hit)) c.negateConstantsValue
  · rw [mem, dst, dest]; exact slot_writes ctx .imag

def mulSpill (s : State) : Region := regionSlice (frame s) 1008 32

theorem mul_spill_inside {base : Address} (c : Invocation base) (p : Address)
    (hit : (mulSpill c.cpu).Contains p) : (nestedFrame c.cpu).Contains p := by
  exact regionSlice_subset _ _ _ _ _ (frame_valid c) (by decide) (by decide)
    (by change 1040 ≤ 1168; decide) p hit

theorem mul_spill_valid {base : Address} (c : Invocation base) : (mulSpill c.cpu).Valid :=
  regionSlice_valid _ _ _ (frame_valid c) (by change 1008 + 32 ≤ 1168; decide)

theorem mul_spill_address {base : Address} {c : Invocation base} {s : State}
    (stack : s.sp = (layout c.cpu).temporary) :
    Crypto.BlsFpMul.ARM64.frameAddress s = (mulSpill c.cpu).base := by
  unfold Crypto.BlsFpMul.ARM64.frameAddress mulSpill frame
  rw [stack, Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide)]
  change c.cpu.sp - 128#64 - 32#64 = c.cpu.sp - 160#64
  bv_omega

private theorem table_reads {m : Arm64.Memory} {a : Address} (r : Reads m a) : TableReads m a := by
  have first : m.canRead (a + 0#64) 8 = true := r 0
  rw [BitVec.add_zero] at first
  exact ⟨first, r 1, r 2, r 3, r 4, r 5⟩

theorem multiply_operands {base : Address} {c : Invocation base} {entry : State} (site : Site)
    (mul : site.operation = .multiply) (ctx : CallContext c entry)
    (pc : entry.pc = operationAt .multiply base) (stack : entry.sp = (layout c.cpu).temporary)
    (dest : entry.readReg64 .x2 = (site.destination.area (layout c.cpu)).base)
    (left : entry.readReg64 .x0 = ((leafFirst site).area (layout c.cpu)).base)
    (right : entry.readReg64 .x1 = ((leafSecond site).area (layout c.cpu)).base)
    (canonical : fieldValue entry.mem (entry.readReg64 .x1) < modulus) :
    Crypto.BlsFpMul.ARM64.StagedOperands entry := by
  have address : Crypto.BlsFpMul.ARM64.stagedTableAddress entry = (pool base).base := by
    unfold Crypto.BlsFpMul.ARM64.stagedTableAddress pool Crypto.BlsFpInverse.ARM64.Standard.modulusArea
    rw [nested_product_address, pc]
    rfl
  have save := mul_spill_address (c := c) stack
  have valid := valid_layout c
  have r := tracked_source _ _ (leaf_right site (.inl mul))
  have l := tracked_source _ _ (leaf_input site)
  have w := tracked_destination site
  have reader : Reads entry.mem (entry.readReg64 .x1) := right.symm ▸ slot_reads ctx _ r
  have apart (slot : Slot) (h : slot.tracked) :
      (slot.area (layout c.cpu)).Disjoint (mulSpill c.cpu) :=
    fun p hit => slot_nested_apart c slot h p ⟨hit.1, mul_spill_inside c p hit.2⟩
  have apart' (slot : Slot) (h : slot.tracked) :
      (mulSpill c.cpu).Disjoint (slot.area (layout c.cpu)) :=
    fun p hit => apart slot h p hit.symm
  have expected (slot : Slot) : (slot.area (layout c.cpu)).bytes = 48 := by cases slot <;> rfl
  refine ⟨table_reads (left.symm ▸ slot_reads ctx _ l), ?_, canonical, ?_, ?_, ?_, ?_,
    dest.symm ▸ slot_writes ctx site, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro off member
    simp only [Crypto.BlsFpMul.ARM64.offsets, List.mem_cons, List.not_mem_nil, or_false] at member
    obtain rfl | rfl | rfl | rfl | rfl | rfl := member
    exacts [reader 0, reader 1, reader 2, reader 3, reader 4, reader 5]
  · rw [address]
    apply table_reads
    intro i
    exact pool_grant ctx _ _ (by have := i.isLt; change i.val * 8 + 8 ≤ 56; omega)
  · rw [address]
    exact pool_grant ctx 48 8 (by decide)
  · rw [address]; exact pool_inverse ctx
  · rw [address]; exact pool_value ctx
  · rw [save]
    change (c.cpu.sp - 1168#64 + 1008#64) &&& 15#64 = 0#64
    have eq : c.cpu.sp - 1168#64 + 1008#64 = c.cpu.sp - 160#64 := by bv_omega
    rw [eq]
    exact Crypto.BlsFpToBytes.ARM64.stack_aligned_sub _ _ (eq_of_beq c.alignedSP) (by decide)
  · intro i; rw [save]
    exact caller_region_read _ _ (mul_spill_valid c)
      (fun p h => ctx.read p (c.readStack p (nested_inside c p (mul_spill_inside c p h)))) _ _
      (by have := i.isLt; change 8 * i.val + 8 ≤ 32; omega)
  · intro i; rw [save]
    exact caller_region_write _ _ (mul_spill_valid c)
      (fun p h => ctx.write p (c.writeStack p (nested_inside c p (mul_spill_inside c p h)))) _ _
      (by have := i.isLt; change 8 * i.val + 8 ≤ 32; omega)
  · rw [save, left, ← expected (leafFirst site)]
    exact Crypto.BlsFp2Square.ARM64.local_apart _ _ (mul_spill_valid c) (slot_valid valid _ l) (apart' _ l)
  · rw [save, right, ← expected (leafSecond site)]
    exact Crypto.BlsFp2Square.ARM64.local_apart _ _ (mul_spill_valid c) (slot_valid valid _ r) (apart' _ r)
  · rw [save, address]
    exact Crypto.BlsFp2Square.ARM64.local_apart _ (pool base) (mul_spill_valid c) c.modulusValid (fun p hit =>
      c.noConstantWrite p (.inr (nested_inside c p (mul_spill_inside c p hit.1))) (.inl (.inr (.inr hit.2))))
  · rw [save, dest, ← expected site.destination]
    exact Crypto.BlsFp2Square.ARM64.local_apart _ _ (slot_valid valid _ w) (mul_spill_valid c) (apart _ w)

end Crypto.BlsFp2Inverse.ARM64
