import Proofs.BlsG1Mul.X86StandardDoubleInvocation
import Proofs.BlsG1Add.X86StandardFront

namespace Crypto.BlsG1Mul.Standard.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Double (Layout pointRegion pointValue coordinates inputValue inputSlot)
open Crypto.BlsG1Add.ARM64 (word_store_outside)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.BlsFp2Mul (fieldRegion fieldValue read_field_agree)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open EthLib.Cryptography.Bls (G1 Fp)
set_option maxRecDepth 18000
set_option maxHeartbeats 500000

theorem link_write_frame {sp : Val} {m : Mem} {link : Val} (valid : (callSlot sp).Valid)
    (p : Val) (away : ¬(callSlot sp).Contains p) :
    (byteView (m.writeSize .q (sp-8#64) link)).cells p = (byteView m).cells p := by
  rw [byteView_write64]
  exact word_store_outside _ _ _ valid away

theorem loaded_from_cells {bytes : List (Array UInt8)} {base : Val} {s t : Cpu}
    (before : loaded bytes base s) (valid : (⟨base,byteLength bytes⟩ : Region).Valid)
    (same : ∀ p, (⟨base,byteLength bytes⟩ : Region).Contains p → (byteView t.mem).cells p = (byteView s.mem).cells p) :
    loaded bytes base t := by
  intro i inside
  have cells := same _ (caller_region_contains_offset _ valid _ inside)
  have read := read8_of_cell _ cells
  exact (congrArg UInt8.ofBitVec read).trans (before i inside)

theorem pool_words_from_cells {r : Region} {s t : Cpu}
    (valid : r.Valid) (large : 48 ≤ r.bytes)
    (same : ∀ p, r.Contains p → (byteView t.mem).cells p = (byteView s.mem).cells p) :
    readWords (byteView t.mem) r.base = readWords (byteView s.mem) r.base := by
  have shape : fieldRegion r.base = slice r 0 48 := by simp [fieldRegion,slice]
  exact read_field_agree _ (shape.symm ▸ slice_valid _ _ _ valid large (by decide)) (fun p hit => by
    rw [shape] at hit
    exact same p (slice_inside _ _ _ valid large (by decide) p hit))

theorem pool_inverse_from_cells {r : Region} {s t : Cpu}
    (valid : r.Valid) (size : r.bytes = 56)
    (same : ∀ p, r.Contains p → (byteView t.mem).cells p = (byteView s.mem).cells p) :
    t.mem.readSize .q (r.base+48#64) = s.mem.readSize .q (r.base+48#64) := by
  rw [byteView_read64,byteView_read64]
  apply read64_eq_of_cells
  intro j
  rw [show (48#64 : Val) = BitVec.ofNat 64 48 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact same _ (caller_region_contains_offset _ valid _ (by rw [size]; have := j.isLt; omega))

theorem canonical_point_coordinates {l : Layout} {m : Arm64.Memory} {p : G1 Fp}
    (value : pointValue m l.source = coordinates p) :
    ∀ i, inputValue l m i < modulus := by
  intro i
  rcases i with ⟨i,hi⟩
  have disj : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases disj with rfl | rfl | rfl
  · have x := congrArg Prod.fst value
    change fieldValue m l.source = Crypto.BlsFp6Mul.fromFp p.x at x
    change fieldValue m (l.source+0#64) < modulus
    rw [BitVec.add_zero,x]
    exact p.x.lt
  · have y := congrArg (fun t : Nat × Nat × Nat => t.2.1) value
    change fieldValue m (l.source+48#64) = Crypto.BlsFp6Mul.fromFp p.y at y
    change fieldValue m (l.source+48#64) < modulus
    rw [y]
    exact p.y.lt
  · have z := congrArg (fun t : Nat × Nat × Nat => t.2.2) value
    change fieldValue m (l.source+96#64) = Crypto.BlsFp6Mul.fromFp p.z at z
    change fieldValue m (l.source+96#64) < modulus
    rw [z]
    exact p.z.lt

#print axioms canonical_point_coordinates
end Crypto.BlsG1Mul.Standard.X86_64
