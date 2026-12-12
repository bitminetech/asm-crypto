import Proofs.Ed25519Sign.RISCV64RootExit
import Proofs.Ed25519Sign.RISCV64Values

namespace Crypto.Ed25519.Sign.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (writeWords_byte writeWords_outside read64_byte)
open Crypto.Poly1305.RISCV64 (execute)

set_option maxRecDepth 16000

abbrev signaturePrefix (root : CPU) := regionSlice (signatureRegion root) 0 32

theorem copyWordMemory {base root scope s} (layout : RootLayout base root scope)
    (cursor : Cursor base root s 200) :
    (execute copyR s).mem =
      Crypto.HMACSHA256.ARM64.writeWords s.mem (root.reg 12#5) (copiedWord s) 4 := by
  have sig := layout.wrapper.signature.ram.noWrap
  have bound : (signaturePrefix root).Valid := regionSlice_valid _ _ _ sig (by change 0 + 32 ≤ 64; decide)
  rw [← cursor.signature]
  apply copyR_memory
  intro j fit
  have address : s.reg 2#5 + BitVec.ofNat 64 (64 + j) =
      (regionSlice (rootFrame root) 1424 32).base + BitVec.ofNat 64 j := by
    change _ = frameBase root + BitVec.ofNat 64 1424 + BitVec.ofNat 64 j
    rw [show (1424 : Nat) = 1360 + 64 from rfl, workspace, cursor.stack, BitVec.ofNat_add, ← BitVec.add_assoc]
  rw [address, cursor.signature]
  have step := caller_outside_delta (signaturePrefix root) bound ((regionSlice (rootFrame root) 1424 32).base + BitVec.ofNat 64 j)
  apply (show _ → _ from by simpa only [signaturePrefix, regionSlice, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using step)
  intro here
  have sourceValid := regionSlice_valid (rootFrame root) 1424 32 layout.expand.stack.noWrap (by change 1424 + 32 ≤ 1952; decide)
  have src := caller_region_contains_offset (regionSlice (rootFrame root) 1424 32) sourceValid j fit
  exact layout.signatureApart _ ⟨regionSlice_inside (signatureRegion root) 0 32 sig (by change 0 + 32 ≤ 64; decide) _ (by simpa only [regionSlice, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using here),
    regionSlice_inside (rootFrame root) 1424 32 layout.expand.stack.noWrap (by change 1424 + 32 ≤ 1952; decide) _ src⟩

theorem copiedValues {base root scope before out} {r s : Vector UInt8 32}
    (layout : RootLayout base root scope) (cursor : Cursor base root before 200)
    (source : FrameBytes root before 1424 r) (upper : BytesAt before (root.reg 12#5 + 32#64) s)
    (memory : ∀ p, scope.protected p → out.mem.read8 p = (execute copyR before).mem.read8 p) :
    BytesAt out (root.reg 12#5) (r ++ s) ∧
      (∀ p, scope.protected p → ¬(signaturePrefix root).Contains p → out.mem.read8 p = before.mem.read8 p) := by
  have policy := layout.wrapper.signature.ram.noWrap
  have firstValid : (signaturePrefix root).Valid := regionSlice_valid _ _ _ policy (by change 0 + 32 ≤ 64; decide)
  have mem := copyWordMemory layout cursor
  have keeps (p : Addr) (held : scope.protected p) (apart : ¬(signaturePrefix root).Contains p) :
      out.mem.read8 p = before.mem.read8 p := by
    rw [memory p held, mem]
    have distance := caller_outside_delta (signaturePrefix root) firstValid p apart
    apply read8_of_cell _ (writeWords_outside _ _ _ 4 p ?_)
    simpa only [signaturePrefix, regionSlice, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using distance
  refine ⟨?_, keeps⟩
  intro i
  have observed := caller_region_contains_offset (signatureRegion root) policy i.val i.isLt
  have owned := layout.wrapper.signatureOwned _ observed
  by_cases lower : i.val < 32
  · rw [Vector.getElem_append_left lower, memory _ (.inr owned), mem]
    let j : Fin 8 := ⟨i.val % 8, Nat.mod_lt _ (by decide)⟩
    have hi : i.val / 8 < 4 := by omega
    have index : 8 * (i.val / 8) + j.val = i.val := by dsimp [j]; omega
    have read := writeWords_byte before.mem (root.reg 12#5) (copiedWord before) 4 (i.val / 8) j hi (by decide)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, index] at read
    rw [read, copiedWord, read64_byte, cursor.stack, BitVec.add_assoc, ← BitVec.ofNat_add,
      Nat.add_assoc, index]
    have value := source ⟨i.val, lower⟩
    change before.mem.read8 (frameBase root + BitVec.ofNat 64 1424 + BitVec.ofNat 64 i.val) = _ at value
    rw [show (1424 : Nat) = 1360 + 64 from rfl, workspace, BitVec.add_assoc, ← BitVec.ofNat_add] at value
    exact value
  · rw [Vector.getElem_append_right i.isLt (by omega : 32 ≤ i.val)]
    have fit : i.val - 32 < 32 := by have := i.isLt; omega
    have eq : root.reg 12#5 + BitVec.ofNat 64 i.val =
        (regionSlice (signatureRegion root) 32 32).base + BitVec.ofNat 64 (i.val - 32) := by
      change _ = root.reg 12#5 + BitVec.ofNat 64 32 + BitVec.ofNat 64 (i.val - 32)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 32 + (i.val - 32) = i.val by omega]
    have this := caller_region_contains_offset (regionSlice (signatureRegion root) 32 32)
      (regionSlice_valid _ _ _ policy (by change 32 + 32 ≤ 64; decide)) (i.val - 32) fit
    have away (h : (signaturePrefix root).Contains (root.reg 12#5 + BitVec.ofNat 64 i.val)) : False :=
      regionSlices_disjoint (signatureRegion root) 0 32 32 32 policy (by decide) (by change 32 + 32 ≤ 64; decide) _ ⟨h, eq.symm ▸ this⟩
    rw [keeps _ (.inr owned) away, eq]
    exact upper ⟨i.val - 32, fit⟩

#print axioms copiedValues
end Crypto.Ed25519.Sign.RISCV64
