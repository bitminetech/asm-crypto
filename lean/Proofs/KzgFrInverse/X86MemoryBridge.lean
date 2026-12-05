import Proofs.KzgFrInverse.X86SetupMemory

namespace Crypto.Kzg.FrInverse.X86_64

open X86 Crypto.Baseline
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)

theorem block_agrees {m n : Mem} (region : Region) (valid : region.Valid) (size : 32 ≤ region.bytes)
    (agree : ∀ p, region.Contains p → (byteView m).cells p = (byteView n).cells p) :
    readLimbs m region.base = readLimbs n region.base := by
  have one (offset : Nat) (fits : offset + 8 ≤ 32) :
      (byteView m).read64 (region.base + BitVec.ofNat 64 offset) =
        (byteView n).read64 (region.base + BitVec.ofNat 64 offset) := by
    apply read64_eq_of_cells
    intro i
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact agree _ (caller_region_contains_offset _ valid _ (by have := i.isLt; omega))
  have zero : (byteView m).read64 region.base = (byteView n).read64 region.base := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using one 0 (by decide)
  simp only [readLimbs, zero, one 8 (by decide), one 16 (by decide), one 24 (by decide)]

theorem copy32_value {m n : Mem} {src dst : Val}
    (effect : byteView n = writeWords (byteView m) dst
      (fun i => (byteView m).read64 (src + BitVec.ofNat 64 (8 * i))) 4) :
    readLimbs n dst = readLimbs m src := by
  have one (i : Fin 4) :
      (byteView n).read64 (dst + BitVec.ofNat 64 (8 * i.val)) = (byteView m).read64 (src + BitVec.ofNat 64 (8 * i.val)) := by
    rw [effect]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  have a := one 0
  have b := one 1
  have c := one 2
  have d := one 3
  have zero : (byteView n).read64 dst = (byteView m).read64 src := by
    simpa only [show BitVec.ofNat 64 (8 * (0 : Fin 4).val) = 0#64 from rfl, BitVec.add_zero] using a
  rw [readLimbs, readLimbs, zero, show (byteView n).read64 (dst + 8#64) = _ from b,
    show (byteView n).read64 (dst + 16#64) = _ from c, show (byteView n).read64 (dst + 24#64) = _ from d]
  rfl

theorem copy32_frame {m n : Mem} {src : Val} {dst : Region} (valid : dst.Valid) (size : dst.bytes = 32)
    (effect : byteView n = writeWords (byteView m) dst.base
      (fun i => (byteView m).read64 (src + BitVec.ofNat 64 (8 * i))) 4) :
    ∀ p, ¬dst.Contains p → (byteView n).cells p = (byteView m).cells p := by
  intro p outside
  have delta := caller_outside_delta dst valid p outside
  rw [size] at delta
  rw [effect]
  exact writeWords_outside _ _ _ _ _ delta

end Crypto.Kzg.FrInverse.X86_64
