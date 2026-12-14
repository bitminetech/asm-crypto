import Proofs.Secp256k1ModPow.RISCVCopies
import Proofs.Secp256k1ModPow.RISCVChildResult
import Proofs.P256ModPow.WordBits
import Proofs.P256ModPow.Exponent

namespace Crypto.Secp256k1.ModPow.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlices_disjoint regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)

structure Pointers (s t : CPU) : Prop where
  stack : t.reg 2 = s.reg 2
  destination : t.reg 9 = s.reg 9
  exponent : t.reg 18 = s.reg 18
  table : t.reg 19 = s.reg 19

theorem Pointers.trans {s t u : CPU} (a : Pointers s t) (b : Pointers t u) : Pointers s u :=
  ⟨b.stack.trans a.stack, b.destination.trans a.destination, b.exponent.trans a.exponent, b.table.trans a.table⟩

theorem RoundProduct.pointers {site : ProductSite} {s t : CPU} (step : RoundProduct site s t) : Pointers s t :=
  ⟨step.stack, step.output, step.exponent, step.table⟩

theorem Pointers.work_area {s t : CPU} (p : Pointers s t) : workArea t = workArea s := by
  simp only [workArea, p.stack]

theorem Pointers.initial_slot {s t : CPU} (p : Pointers s t) : inputSlot t = inputSlot s := by
  simp only [inputSlot, p.work_area]

theorem Pointers.result_slot {s t : CPU} (p : Pointers s t) : resultSlot t = resultSlot s := by
  simp only [resultSlot, p.work_area]

theorem Pointers.table_region {s t : CPU} (p : Pointers s t) : tableRegion t = tableRegion s := by
  simp only [tableRegion, p.table]

theorem Pointers.exponent_region {s t : CPU} (p : Pointers s t) : exponentRegion t = exponentRegion s := by
  simp only [exponentRegion, p.exponent]

theorem Pointers.layout {s t : CPU} (p : Pointers s t) (geo : RoundLayout s) : RoundLayout t := by
  constructor
  · rw [p.work_area]; exact geo.stack
  · rw [p.exponent_region]; exact geo.exponent
  · rw [p.table_region]; exact geo.table
  · rw [p.work_area, p.exponent_region]; exact geo.separateExponent
  · rw [p.work_area, p.table_region]; exact geo.separateTable

theorem read_word_of_agreement (old new : Arm64.Memory) (r : Region) (valid : r.Valid)
    (same : ∀ p, r.Contains p → new.cells p = old.cells p) (off : Nat) (fits : off + 8 ≤ r.bytes) :
    new.read64 (r.base + BitVec.ofNat 64 off) = old.read64 (r.base + BitVec.ofNat 64 off) := by
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact same _ (caller_region_contains_offset r valid _ (by have := j.isLt; omega))

theorem read_limbs_of_agreement (old new : Arm64.Memory) (r : Region) (valid : r.Valid) (size : 32 ≤ r.bytes)
    (same : ∀ p, r.Contains p → new.cells p = old.cells p) : readLimbs new r.base = readLimbs old r.base := by
  have first := read_word_of_agreement old new r valid same 0 (by omega)
  rw [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] at first
  unfold readLimbs
  rw [first, read_word_of_agreement old new r valid same 8 (by omega),
    read_word_of_agreement old new r valid same 16 (by omega), read_word_of_agreement old new r valid same 24 (by omega)]

structure StableInputs (s t : CPU) : Prop where
  base : multiplicand t = multiplicand s
  modulus : modulus t = modulus s
  inverse : inverse t = inverse s
  exponent : exponentValue t = exponentValue s

theorem Pointers.unchanged {s t : CPU} (p : Pointers s t) (m : t.mem = s.mem) : StableInputs s t := by
  constructor
  · simp only [multiplicand, m, p.initial_slot]
  · simp only [modulus, m, p.table_region]
  · simp only [inverse, m, p.table_region]
  · simp only [exponentValue, m, p.exponent_region]

theorem Pointers.ready {s t : CPU} (p : Pointers s t) (m : t.mem = s.mem) (r : RoundReady s) : RoundReady t := by
  have inputs := p.unchanged m
  have acc : accumulator t = accumulator s := by simp only [accumulator, m, p.result_slot]
  refine ⟨p.layout r.geometry, ?_, ?_, ?_⟩
  · rw [inputs.modulus, inputs.inverse]; exact r.modulo
  · rw [inputs.base, inputs.modulus]; exact r.baseReduced
  · rw [acc, inputs.modulus]; exact r.productReduced

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside writeWords_word)

open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.P256.ModAdd (Words)

theorem memory_copy_words (m source : Arm64.Memory) (dest src : Addr) :
    readLimbs (writeWords m dest (fun i => source.read64 (src + BitVec.ofNat 64 (8 * i))) 4) dest =
      readLimbs source src := by
  let data := fun i => source.read64 (src + BitVec.ofNat 64 (8 * i))
  have words (i : Fin 4) :
      (writeWords m dest data 4).read64 (dest + BitVec.ofNat 64 (8 * i.val)) = data i.val :=
    writeWords_word m dest data 4 i.val i.isLt (by decide)
  have first := words 0
  change (writeWords m dest data 4).read64 (dest + 0#64) = source.read64 (src + 0#64) at first
  rw [BitVec.add_zero, BitVec.add_zero] at first
  unfold readLimbs
  rw [first, show (writeWords m dest data 4).read64 (dest + 8#64) = source.read64 (src + 8#64) from words 1,
    show (writeWords m dest data 4).read64 (dest + 16#64) = source.read64 (src + 16#64) from words 2,
    show (writeWords m dest data 4).read64 (dest + 24#64) = source.read64 (src + 24#64) from words 3]

theorem word_writes_frame (m : Arm64.Memory) (r : Region) (space : r.Valid) (width : 32 ≤ r.bytes)
    (words : Nat → Addr) (p : Addr) (outside : ¬r.Contains p) :
    (writeWords m r.base words 4).cells p = m.cells p :=
  writeWords_outside m r.base words 4 p (width.trans (caller_outside_delta r space p outside))

theorem Pointers.square_slot {s t : CPU} (p : Pointers s t) : squareSlot t = squareSlot s := by
  rw [squareSlot, squareSlot, p.work_area]

theorem Pointers.preserved {s t : CPU} (regs : Pointers s t) (geo : RoundLayout s)
    (frame : ∀ p, ¬(nestedStack s).Contains p → ¬(resultSlot s).Contains p → ¬(squareSlot s).Contains p → t.mem.cells p = s.mem.cells p) : StableInputs s t := by
  let p := regs
  have outer (r : Region) (sep : (workArea s).Disjoint r) (a : Addr) (hit : r.Contains a) :
      t.mem.cells a = s.mem.cells a := by
    refine frame a ?_ ?_ ?_
    · exact fun h => sep a ⟨regionSlice_inside _ 0 32 geo.stack (by change 32 ≤ 128; decide) a h, hit⟩
    · exact fun h => sep a ⟨regionSlice_inside _ 64 32 geo.stack (by change 96 ≤ 128; decide) a h, hit⟩
    · exact fun h => sep a ⟨regionSlice_inside _ 96 32 geo.stack (by change 128 ≤ 128; decide) a h, hit⟩
  have base (a : Addr) (hit : (inputSlot s).Contains a) : t.mem.cells a = s.mem.cells a := by
    have first := regionSlices_disjoint (workArea s) 0 32 32 32 geo.stack (by decide) (by change 64 ≤ 128; decide)
    have second := regionSlices_disjoint (workArea s) 32 32 64 32 geo.stack (by decide) (by change 96 ≤ 128; decide)
    have tmpApart := regionSlices_disjoint (workArea s) 32 32 96 32 geo.stack (by decide) (by change 128 ≤ 128; decide)
    exact frame a (fun h => first a ⟨h, hit⟩) (fun h => second a ⟨hit, h⟩) (fun h => tmpApart a ⟨hit, h⟩)
  have m := outer (tableRegion s) geo.separateTable
  have e := outer (exponentRegion s) geo.separateExponent
  constructor
  · change (readLimbs t.mem (inputSlot t).base).value = _
    rw [p.initial_slot, read_limbs_of_agreement _ _ _ geo.left_valid (by change 32 ≤ 32; decide) base]
  · change (readLimbs t.mem (tableRegion t).base).value = _
    rw [p.table_region, read_limbs_of_agreement _ _ _ geo.table (by change 32 ≤ 40; decide) m]
  · change (t.mem.read64 ((tableRegion t).base + 32#64)).toNat = _
    rw [p.table_region, read_word_of_agreement _ _ _ geo.table m 32 (by change 40 ≤ 40; decide)]
  · change (readLimbs t.mem (exponentRegion t).base).value = _
    rw [p.exponent_region, read_limbs_of_agreement _ _ _ geo.exponent (by change 32 ≤ 32; decide) e]

theorem RoundProduct.stable {site : ProductSite} {s t : CPU}
    (step : RoundProduct site s t) (g : RoundLayout s) : StableInputs s t := by
  apply step.pointers.preserved g
  intro p stack acc tmp
  apply step.frame p stack
  cases site
  · exact tmp
  · exact acc

theorem RoundProduct.next_ready {s t : CPU}
    (step : RoundProduct .multiply s t) (ready : RoundReady s) : RoundReady t := by
  let same := step.stable ready.geometry
  refine ⟨step.pointers.layout ready.geometry, ?_, ?_, ?_⟩
  · rw [same.modulus, same.inverse]; exact ready.modulo
  · rw [same.base, same.modulus]; exact ready.baseReduced
  · unfold accumulator
    rw [show resultSlot t = ProductSite.multiply.dstSlot t from rfl, step.value, same.modulus]
    exact ref_bound _ _ _ ready.modulo.positive

end Crypto.Secp256k1.ModPow.RISCV64
