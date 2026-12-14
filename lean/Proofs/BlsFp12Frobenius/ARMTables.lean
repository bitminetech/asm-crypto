import Proofs.BlsFp12Frobenius.ARMFragments

namespace Crypto.BlsFp12Frobenius.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.Poly1305 (Word)
open Crypto.Kzg.FrMul (pack)
open Crypto.BlsFp6Neg (readFp2 fp2_bytes_agree)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

set_option maxRecDepth 12000

def TablesStable (base : Word) (initial current : Arm64.Memory) :=
  ∀ (t : Table) p, (t.region base).Contains p → current.cells p = initial.cells p

theorem Prefix.tables {base : Word} (c : Invocation base) {n : Nat} {s : Arm64.State}
    (before : Prefix (input c.cpu) (output c.cpu) (stack c.cpu) c.cpu.mem s.mem n) :
    TablesStable base c.cpu.mem s.mem :=
  fun table p held => before.outside p (fun hit => c.stackTable table p ⟨hit, held⟩)
    (fun hit => c.outputTable table p ⟨hit, held⟩)

theorem TableSnapshot.read16 {m n : Arm64.Memory} {r : Region} (valid : r.Valid)
    (stable : ∀ p, r.Contains p → m.cells p = n.cells p) (off : Nat) (fits : off + 2 ≤ r.bytes) :
    m.read16 (r.base + BitVec.ofNat 64 off) = n.read16 (r.base + BitVec.ofNat 64 off) := by
  unfold Arm64.Memory.read16
  simp only [BitVec.add_zero]
  congr 1
  · apply read8_of_cell
    rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
    exact stable _ (caller_region_contains_offset _ valid _ (by omega))
  · exact read8_of_cell _ (stable _ (caller_region_contains_offset _ valid _ (by omega)))

theorem TableSnapshot.read64 {m n : Arm64.Memory} {r : Region} (valid : r.Valid)
    (stable : ∀ p, r.Contains p → m.cells p = n.cells p) (off : Nat) (fits : off + 8 ≤ r.bytes) :
    m.read64 (r.base + BitVec.ofNat 64 off) = n.read64 (r.base + BitVec.ofNat 64 off) := by
  apply read64_eq_of_cells
  intro i
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have := i.isLt
  exact stable _ (caller_region_contains_offset _ valid _ (by omega))

theorem TableSnapshot.words {m n : Arm64.Memory} {r : Region} (valid : r.Valid)
    (stable : ∀ p, r.Contains p → m.cells p = n.cells p) (count : Nat) (fits : 8*count ≤ r.bytes) :
    BlsFp2Mul.ARM64.readWords m r.base count = BlsFp2Mul.ARM64.readWords n r.base count := by
  unfold BlsFp2Mul.ARM64.readWords
  apply List.map_congr_left
  intro i hit
  have bound := List.mem_range.mp hit
  exact TableSnapshot.read64 valid stable (8 * i) (by omega)

theorem TablesStable.index_reads {base : Word} (c : Invocation base) {s : Arm64.State}
    (stable : TablesStable base c.cpu.mem s.mem)
    (read : ∀ p n, c.cpu.mem.canRead p n = true → s.mem.canRead p n = true) (i : Fin 6) :
    IndexReads base s i := by
  have fit : (positions base).Valid := c.tablesValid .positions
  have validLow : 4 * i.val + 2 ≤ (positions base).bytes := by change _ ≤ 24; have := i.isLt; omega
  have validHigh : 4 * i.val + 2 + 2 ≤ (positions base).bytes := by change _ ≤ 24; have := i.isLt; omega
  have equals : (positions base).base + BitVec.ofNat 64 (4 * i.val + 2) = positionAddr base i + 2#64 := by
    simp only [positionAddr, BitVec.ofNat_add, BitVec.add_assoc]
  refine ⟨read _ _ (caller_region_read _ _ fit (c.readTable .positions) _ _ validLow), ?_, ?_, ?_⟩
  · rw [← equals]
    exact read _ _ (caller_region_read _ _ fit (c.readTable .positions) _ _ validHigh)
  · exact (TableSnapshot.read16 fit (stable .positions) _ validLow).trans (c.offsets i)
  · rw [← equals]
    have h := c.degrees i
    rw [← equals] at h
    exact (TableSnapshot.read16 fit (stable .positions) _ validHigh).trans h

theorem TablesStable.factor {base : Word} (c : Invocation base) {s : Arm64.State}
    (stable : TablesStable base c.cpu.mem s.mem) (i : Fin 6) :
    readFp2 s.mem (laneAddr (powers base).base i) = table i :=
  (fp2_bytes_agree _ _ (powers_valid c i) (fun p held => stable .powers p (powers_inside c i p held))).trans (c.tableWords i)

theorem TablesStable.negValue {base : Word} (c : Invocation base) {s : Arm64.State}
    (stable : TablesStable base c.cpu.mem s.mem) :
    pack (BlsFp2Mul.ARM64.readWords s.mem (negPool base).base 6) = BlsFpNeg.modulus := by
  rw [TableSnapshot.words (r := negPool base) (c.tablesValid .negPool) (stable .negPool) 6 (by change 48 ≤ 48; decide)]
  exact c.negValue

theorem TablesStable.modulus {base : Word} (c : Invocation base) {s : Arm64.State}
    (stable : TablesStable base c.cpu.mem s.mem) :
    pack (BlsFp2Mul.ARM64.readWords s.mem (constants base).base 6) = BlsFpNeg.modulus := by
  rw [TableSnapshot.words (r := constants base) (c.tablesValid .modulus) (stable .modulus) 6 (by change 48 ≤ 56; decide)]
  exact c.modulusValue

theorem TablesStable.inverse {base : Word} (c : Invocation base) {s : Arm64.State}
    (stable : TablesStable base c.cpu.mem s.mem) :
    s.mem.read64 ((constants base).base + 48#64) = BitVec.ofNat 64 BlsFpMul.negInverse := by
  rw [TableSnapshot.read64 (r := constants base) (c.tablesValid .modulus) (stable .modulus) 48 (by change 56 ≤ 56; decide)]
  exact c.inverseValue

theorem TablesStable.square {base : Word} (c : Invocation base) {s : Arm64.State}
    (stable : TablesStable base c.cpu.mem s.mem) :
    pack (BlsFp2Mul.ARM64.readWords s.mem (squared base).base 12) = BlsFpNeg.modulus * BlsFpNeg.modulus := by
  rw [TableSnapshot.words (r := squared base) (c.tablesValid .squared) (stable .squared) 12 (by change 96 ≤ 96; decide)]
  exact c.squareValue

end Crypto.BlsFp12Frobenius.ARM64
