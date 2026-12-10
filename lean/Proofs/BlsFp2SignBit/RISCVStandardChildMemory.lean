import Proofs.BlsFp2SignBit.RISCVStandardChildScope

namespace Crypto.BlsFp2SignBit.RISCV64.StandardCall

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU)
open Crypto.Poly1305.RISCV64 (loaded)
open Crypto.Keccak256 (byteLength CodeLoaded)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (CellsOnRange canRead_cells_eq canWrite_cells_eq canExec_cells_eq
  read8_of_cell caller_region_contains_offset)

variable {base : Addr} {c : Invocation base} {upper : Bool} {actual : CPU}

theorem ChildPoint.image_held (_ : ChildPoint c upper actual) (image : ChildImage)
    (off : Nat) (inside : off < byteLength image.bytes + 2) :
    (childScope base actual).protected (image.address (signBase base) + BitVec.ofNat 64 off) :=
  .inl (.inl ⟨image, caller_region_contains_offset _ (c.imageValid (.sign image)) off inside⟩)

theorem ChildPoint.code_loaded (g : ChildPoint c upper actual) (r : ChildImage) :
    loaded r.bytes (r.address (signBase base)) g.view := by
  intro i inside
  have cell := g.agrees.memory _ (g.image_held r i (by omega))
  exact (congrArg UInt8.ofBitVec (read8_of_cell _ cell)).trans (g.images r i inside)

theorem ChildPoint.can_execute (g : ChildPoint c upper actual) (r : ChildImage) :
    g.view.mem.canExec (r.address (signBase base)) (byteLength r.bytes + 2) = true := by
  rw [canExec_cells_eq _ actual.mem _ _ (fun i h => g.agrees.memory _ (g.image_held r i h))]
  exact g.executable r

private theorem one_cell (g : ChildPoint c upper actual) (p : Addr)
    (held : (childScope base actual).protected p) : CellsOnRange g.view.mem actual.mem p 1 := by
  intro i bound
  have zero : i = 0 := by omega
  simpa only [zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using g.agrees.memory p held

theorem ChildPoint.read_byte (g : ChildPoint c upper actual) (p : Addr)
    (held : (childScope base actual).protected p) (grant : actual.mem.canRead p 1 = true) :
    g.view.mem.canRead p 1 = true := by rwa [canRead_cells_eq _ _ _ _ (one_cell g p held)]

theorem ChildPoint.write_byte (g : ChildPoint c upper actual) (p : Addr)
    (held : (childScope base actual).exclusive p) (grant : actual.mem.canWrite p 1 = true) :
    g.view.mem.canWrite p 1 = true := by rwa [canWrite_cells_eq _ _ _ _ (one_cell g p (.inr held))]

theorem ChildPoint.read_word (g : ChildPoint c upper actual) (r : Region) (valid : r.Valid)
    (held : ∀ p, r.Contains p → (childScope base actual).protected p) (off : Nat) (fits : off + 8 ≤ r.bytes) :
    g.view.mem.read64 (r.base + BitVec.ofNat 64 off) = actual.mem.read64 (r.base + BitVec.ofNat 64 off) := by
  apply read64_eq_of_cells
  intro j
  apply g.agrees.memory
  apply held
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ valid _ (by have inside := j.isLt; omega)

theorem ChildPoint.read_limbs (g : ChildPoint c upper actual) (r : Region) (valid : r.Valid)
    (held : ∀ p, r.Contains p → (childScope base actual).protected p) (fits : 48 ≤ r.bytes) :
    readLimbs g.view.mem r.base = readLimbs actual.mem r.base := by
  have first := g.read_word r valid held 0 (by omega)
  simp only [BitVec.add_zero] at first
  unfold readLimbs
  rw [first, g.read_word r valid held 8 (by omega),
    g.read_word r valid held 16 (by omega), g.read_word r valid held 24 (by omega),
    g.read_word r valid held 32 (by omega), g.read_word r valid held 40 (by omega)]

theorem ChildPoint.input_held (g : ChildPoint c upper actual) (p : Addr)
    (held : (coefficient c.cpu upper).Contains p) : (childScope base actual).protected p := by
  have own : (Crypto.BlsFpSignBit.RISCV64.StandardCall.inputRegion actual).Contains p := g.input_region ▸ held
  exact .inl (.inr (.inr (.inr ⟨own, fun out => g.slot_input p ⟨out, own⟩⟩)))

theorem ChildPoint.constant_held (_ : ChildPoint c upper actual) (p : Addr)
    (held : (constantPool base).Contains p) : (childScope base actual).protected p :=
  .inl (.inr (.inl held))

theorem ChildPoint.child_constant_held (_ : ChildPoint c upper actual) (p : Addr)
    (held : (childPool base).Contains p) : (childScope base actual).protected p :=
  .inl (.inr (.inr (.inl held)))

end Crypto.BlsFp2SignBit.RISCV64.StandardCall
