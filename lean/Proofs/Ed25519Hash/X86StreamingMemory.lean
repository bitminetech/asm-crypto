import Proofs.Ed25519Hash.X86UpdateChild
import Proofs.SHA512Update.ARM64Result

namespace Crypto.Ed25519.Hash.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.SHA512Update.ARM64 (readInput initialContext readInput_matches_cells)
open Crypto.SHA512Block.X86_64 (blockImage)
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.SHA512CallerRebindImage.X86_64 (update)

theorem input_kept {ctx : Val} {before after : Mem} (valid : (⟨ctx, 200⟩ : Region).Valid)
    (keep : ∀ p, (⟨ctx, 200⟩ : Region).Contains p → after.read p = before.read p) :
    readInput (byteView after) ctx = readInput (byteView before) ctx := by
  let arm := (default : Arm64.State).writeReg64 .x0 ctx
  have x0 : arm.readReg64 .x0 = ctx := by
    simp [arm, Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write]
  have reg : initialContext arm = ⟨ctx, 200⟩ := by simp [initialContext, x0]
  have h := readInput_matches_cells arm (byteView after) (byteView before) (reg.symm ▸ valid)
    (fun p hit => congrArg (fun b => some (none, b)) (keep p (reg ▸ hit)))
  rw [x0] at h
  exact input_eq_of_components _ _ h.chain h.count h.tail

theorem loaded_kept {image addr r before after}
    (valid : (r : Region).Valid)
    (pos : addr = r.base + BitVec.ofNat 64 offset)
    (fit : offset + byteLength image ≤ r.bytes)
    (old : loaded image addr before)
    (keep : ∀ p, r.Contains p → after.mem.read p = before.mem.read p) :
    loaded image addr after := by
  intro i hi
  have same : after.mem.read (addr + BitVec.ofNat 64 i) = before.mem.read (addr + BitVec.ofNat 64 i) := by
    apply keep
    rw [pos, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ valid _ (by omega)
  change UInt8.ofBitVec (after.mem.read _) = _
  rw [same]
  exact old i hi

theorem UpdateCode.kept {profile base rights before after}
    (code : UpdateCode profile base rights before)
    (keep : ∀ p, (shaRegion profile base).Contains p → after.mem.read p = before.mem.read p) :
    UpdateCode profile base rights after := by
  have u : byteLength update = 305 := by decide +kernel
  have b : byteLength blockImage = 1135 := by decide +kernel
  refine { code with
    updateBytes := loaded_kept code.imageValid (offset := 176) rfl (by rw [u]; change 176 + 305 ≤ 2624; decide) code.updateBytes keep
    blockBytes := loaded_kept code.imageValid (offset := 784)
      (by change shaBase profile base + 176#64 + 608#64 = _; rw [BitVec.add_assoc]; rfl)
      (by rw [b]; change 784 + 1135 ≤ 2624; decide) code.blockBytes keep
    table := ?_ }
  intro i
  rw [← code.table i]
  apply Mem.readN_congr
  intro j small
  change j < 8 at small
  apply keep
  have addr : updateBase profile base + 1744#64 + wordOffset i.val + BitVec.ofNat 64 j =
      (shaRegion profile base).base + BitVec.ofNat 64 (1920 + 8 * i.val + j) := by
    change shaBase profile base + 176#64 + 1744#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j =
      shaBase profile base + BitVec.ofNat 64 (1920 + 8 * i.val + j)
    rw [BitVec.ofNat_add, BitVec.ofNat_add, BitVec.add_assoc (shaBase profile base) 176#64 1744#64]
    rw [show 176#64 + 1744#64 = 1920#64 by decide]
    simp only [← BitVec.add_assoc]
  rw [addr]
  exact caller_region_contains_offset _ code.imageValid _ (by have := i.isLt; change 1920 + 8 * i.val + j < 2624; omega)

end Crypto.Ed25519.Hash.X86_64
