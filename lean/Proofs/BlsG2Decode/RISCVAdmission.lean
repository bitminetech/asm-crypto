import Proofs.BlsG2Decode.RISCVParserMemory
import Proofs.BlsG2Decode.Canonical

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG2Decode.RISCV64

open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (CPU Addr Access MemorySchedule memoryEvent BorrowAgreement)
open Crypto.RISCV64.SailPort
variable {P Q : Addr → Prop} {env : MemorySchedule P} {tick : Nat}
  {m n k : Machine} {s t u : CPU} {e f : List (List Access)}

open Crypto.Baseline (Region)
open Crypto.BlsG2InSubgroup.RISCV64 (Program codeBytes target subgroupStatic subgroupPools Tables slot flagRegion)
open Crypto.BlsG2Mul.Standard.RISCV64 (Suffix)
open Crypto.BlsG2InSubgroupImage (riscvInstructions)
open Crypto.BlsG2Uncompress.RISCV64 (callerBytes)
open Crypto.BlsG2Double (readPoint)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)

structure PredicateTables (base : Addr) (s : CPU) : Prop where
  program : ∀ t : CPU, t.pc = subgroupBase base → Program (BlsG2InSubgroup.RISCV64.scopeAt t) t s
  padding : Suffix s.mem (subgroupBase base) riscvInstructions #[0x13, 0x00]
  tables : ∀ k (v : CPU), v.pc = target (subgroupBase base) k →
    (∀ p, subgroupStatic (target (subgroupBase base) k) v p k → v.mem.cells p = s.mem.cells p) →
    Tables (target (subgroupBase base) k) v k
  pools : ∀ k (v : CPU), v.pc = target (subgroupBase base) k →
    ∀ p, subgroupPools (target (subgroupBase base) k) v p k → s.mem.canRead p 1 = true

variable {base : Addr} {point : BlsG2Neg.Point}

structure AtPredicate (base : Addr) (s t : CPU) (parsedPoint : BlsG2Neg.Point) : Prop extends Placed s t where
  pc : t.pc = subgroupBase base
  link : t.reg 1 = base + 48#64
  parsed : BlsG2Uncompress.reference (callerBytes s) = some parsedPoint
  written : readPoint t.mem (t.reg 10) = parsedPoint
  same : ∀ p, (scopeAt base s).shared p → t.mem.cells p = s.mem.cells p
  read : ∀ p, (fullStack s).Contains p → t.mem.canRead p 1 = true
  write : ∀ p, (fullStack s).Contains p → t.mem.canWrite p 1 = true

private theorem stack_ram (res : Resources base s) (r : Region) (valid : r.Valid) (pos : 0 < r.bytes)
    (inside : ∀ p, r.Contains p → (fullStack s).Contains p) : RAMWindow r.base r.bytes := by
  have bound (p) (hit : r.Contains p) := res.ram p (.inr (.inl (inside p hit)))
  have first := bound _ (caller_region_contains_offset _ valid 0 pos)
  have last := bound _ (caller_region_contains_offset _ valid (r.bytes - 1) (by omega))
  have width : r.base.toNat + r.bytes ≤ 2^64 := valid
  simp only [RAMWindow, BitVec.add_zero, BitVec.toNat_add, BitVec.toNat_ofNat] at first last
  rw [Nat.mod_eq_of_lt (show r.bytes - 1 < 2^64 by omega),
    Nat.mod_eq_of_lt (show r.base.toNat + (r.bytes - 1) < 2^64 by omega)] at last
  unfold RAMWindow
  omega

def admit_subgroup (res : Resources base s) (tables : PredicateTables base s)
    (h : AtPredicate base s t point) : BlsG2InSubgroup.RISCV64.Resources (subgroupBase base) := by
  have valid := full_stack_valid res.memory
  have aligned : (s.reg 2).toNat % 8 = 0 := by
    have align : (s.reg 2).toNat % 16 = 0 := res.memory.stackAlign
    omega
  have sp := parser_stack_alignment res h.stack
  have split := subgroup_disjoint h.toPlaced valid
  have held (p : Addr) (hit : predicateStatic base p) : (scopeAt base s).shared p :=
    .inr (.inr (.inl hit))
  have prog := tables.program t h.pc
  have code p (hit : codeBytes t p) := h.same p (held p (.inl ⟨t, h.pc, hit⟩))
  have inside p (hit : (predicateStack t).Contains p) : (fullStack s).Contains p :=
    Core.riscv.inside _ valid .predicate p (subgroup_stack h.toPlaced ▸ hit)
  have flags : (flagRegion t).Valid := by
    rw [subgroup_flag h.toPlaced]; exact Core.riscv.slot_valid _ valid .flag
  have slots i p (hit : (slot t i).Contains p) : (fullStack s).Contains p := by
    by_cases localSlot : i = .input
    · subst i
      rw [subgroup_point h.toPlaced] at hit
      exact Core.riscv.inside _ valid .point p hit
    · exact inside p (subgroup_inside h.toPlaced valid i localSlot p hit)
  refine {
    cpu := t, pc := h.pc, aligned := sp.2, returnAligned := ?_
    layout := subgroup_layout h.toPlaced aligned res.memory.room, available := sp.1
    flagValid := flags, flagAligned := ?_, flagRAM := ?_, flagApart := split.1
    inStack := subgroup_inside h.toPlaced valid, childApart := subgroup_child_apart h.toPlaced valid
    savedApart := subgroup_saved_apart h.toPlaced valid, stackRAM := ?_, slotRAM := ?_
    program := prog.lift (fun p hit => (code p hit).symm)
    baseEven := ?_, padding := ?_, separate := ?_, tables := ?_
    reads := fun i p hit => h.read p (slots i p hit), pools := ?_
    readStack := fun p hit => h.read p (inside p hit)
    writes := fun p hit => h.write p (predicate_region h.toPlaced valid p hit)
    canonical := parser_canonical h.parsed h.written }
  · rw [h.link, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
    change (base.toNat + 48) % 2 = 0
    have := res.aligned
    omega
  · change (flagRegion t).base.toNat % 8 = 0
    rw [subgroup_flag h.toPlaced]
    exact Geometry.aligned .riscv _ aligned res.memory.room 3776 (by decide) (by decide)
  · exact stack_ram res _ flags (by change 0 < 8; decide)
      (fun p hit => predicate_region h.toPlaced valid p (.inr hit))
  · have ok : (predicateStack t).Valid := by
      rw [subgroup_stack h.toPlaced]; exact Core.riscv.slot_valid _ valid .predicate
    exact stack_ram res _ ok (by change 0 < 3488; decide) inside
  · intro i
    have ok : (slot t i).Valid := by
      rw [slot, subgroup_locations h.toPlaced, Geometry.slot_region]
      exact Crypto.HMACSHA256.regionSlice_valid _ _ _ valid (Geometry.fits .riscv i)
    exact stack_ram res _ ok (by change 0 < 288; decide) (slots i)
  · rw [h.pc, subgroupBase, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
    have off : (BitVec.ofInt 64 (-1120)).toNat = 18446744073709550496 := by decide
    rw [off]
    have := res.aligned
    omega
  · intro i fit
    have bound : i < 2 := fit
    have hit : codeBytes t (t.pc + BitVec.ofNat 64 (byteLength riscvInstructions + i)) :=
      ⟨.main, _, Nat.add_lt_add_left bound (byteLength riscvInstructions), rfl⟩
    rw [read8_of_cell _ (code _ hit), h.pc]
    exact tables.padding i fit
  · intro p own shared
    have work := predicate_region h.toPlaced valid p own
    rcases shared with ins | ⟨k, v, pc, fixed⟩ | input
    · exact res.separated _ (.inl work) (held _ (.inl ⟨t, h.pc, ins⟩))
    · exact res.separated _ (.inl work) (held _ (.inr ⟨k, v, by rw [pc, h.pc], .inl (pc.symm ▸ fixed)⟩))
    · exact own.elim (fun w => split.2.1 p ⟨w, input⟩) (fun f => split.2.2 p ⟨input, f⟩)
  · rw [h.pc]
    intro k v pc same
    apply tables.tables k v pc
    exact fun p hit => (same p hit).trans (h.same p (held _ (.inr ⟨k, v, pc, .inl (pc.symm ▸ hit)⟩)))
  · rw [h.pc]
    intro k v pc p hit
    have same := h.same p (held _ (.inr ⟨k, v, pc, .inr (pc.symm ▸ hit)⟩))
    apply Eq.trans _ (tables.pools k v pc p hit)
    apply Crypto.ARM64.Imported.canRead_cells_eq
    intro i bound
    have zero : i = 0 := by omega
    simpa [zero] using same


#print axioms admit_subgroup

end Crypto.BlsG2Decode.RISCV64
