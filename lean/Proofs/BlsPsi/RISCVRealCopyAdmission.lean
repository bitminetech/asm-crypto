import Proofs.BlsPsi.RISCVRealCopyReplay
import Proofs.BlsFp2Inverse.RISCVWindows

set_option maxRecDepth 15000

namespace Crypto.BlsPsi.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsFp12Conjugate.RISCV64 (source target)
open Crypto.BlsFp2Inverse.RISCV64 (range_read range_write)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint frame_base_end)

def copyInput (s : CPU) (y : Bool) : Region := regionSlice (frame s) (1648 + if y then 96 else 0) 48
def copyTemporary (s : CPU) : Region := regionSlice (frame s) 1840 48

private theorem source_shape {base : Addr} {c : Invocation base} {s : CPU} (y : Bool)
    (sp : s.reg 2 = c.cpu.reg 2-400#64) :
    copiedRegion (source (realReady y s)) 6 = copyInput c.cpu y := by
  have a := copy_arguments y s
  change copiedRegion (source (Crypto.AES128CTR.RISCV64.runDecoded (copyArgs y) s)) 6 = _
  rw [a.source,sp]
  cases y
  · change (⟨c.cpu.reg 2-400#64+0#64,48⟩ : Region) = ⟨c.cpu.reg 2-2048#64+1648#64,48⟩
    congr 1
    bv_omega
  · change (⟨c.cpu.reg 2-400#64+96#64,48⟩ : Region) = ⟨c.cpu.reg 2-2048#64+1744#64,48⟩
    congr 1
    bv_omega

private theorem target_shape {base : Addr} {c : Invocation base} {s : CPU} (y : Bool)
    (sp : s.reg 2 = c.cpu.reg 2-400#64) :
    copiedRegion (target (realReady y s)) 6 = copyTemporary c.cpu := by
  have a := copy_arguments y s
  change copiedRegion (target (Crypto.AES128CTR.RISCV64.runDecoded (copyArgs y) s)) 6 = _
  rw [a.target,sp]
  change (⟨c.cpu.reg 2-400#64+192#64,48⟩ : Region) = ⟨c.cpu.reg 2-2048#64+1840#64,48⟩
  congr 1
  bv_omega

theorem slice_aligned {base : Addr} (c : Invocation base) (k : Nat)
    (multiple : k % 8 = 0) (bound : k < 2^64) :
    (regionSlice (frame c.cpu) k 48).base.toNat % 8 = 0 := by
  have available := c.stackAvailable
  have align := c.stackAligned
  have finish := frame_base_end (c.cpu.reg 2) 2048 available
  change (c.cpu.reg 2-2048#64).toNat+2048 = (c.cpu.reg 2).toNat at finish
  change ((c.cpu.reg 2-2048#64)+BitVec.ofNat 64 k).toNat % 8 = 0
  rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]
  omega

theorem copy_rights {base : Addr} {c : Invocation base} {s : CPU} (y : Bool)
    (sp : s.reg 2 = c.cpu.reg 2-400#64) :
    CopyLoopRights c (realReady y s) := by
  have src := source_shape (c := c) y sp
  have dst := target_shape (c := c) y sp
  have j : (1648 + if y then 96 else 0)+48 ≤ 2048 := by cases y <;> decide
  have sourceValid : (copyInput c.cpu y).Valid := regionSlice_valid _ _ _ (frame_valid c) j
  have targetValid : (copyTemporary c.cpu).Valid := regionSlice_valid _ _ _ (frame_valid c) (by change 1840 + 48 ≤ 2048; decide)
  refine ⟨src.symm ▸ sourceValid,dst.symm ▸ targetValid,?_,?_,?_⟩
  · rw [src,dst]
    have separate : (copyInput c.cpu y).Disjoint (copyTemporary c.cpu) :=
      regionSlices_disjoint _ _ _ _ _ (frame_valid c) (by cases y <;> decide)
        (by change 1840 + 48 ≤ 2048; decide)
    exact fun p both => separate p both.symm
  · intro i fits
    rw [show source (realReady y s) = (copyInput c.cpu y).base from congrArg Region.base src]
    exact range_read sourceValid (slice_aligned c _ (by cases y <;> decide) (by cases y <;> decide))
      (fun p hp => c.readStack p (regionSlice_inside _ _ _ (frame_valid c) j p hp))
      (8 * i) (by omega) (by change 8 * i + 8 ≤ 48; omega)
  · intro i fits
    rw [show target (realReady y s) = (copyTemporary c.cpu).base from congrArg Region.base dst]
    exact range_write targetValid (slice_aligned c 1840 (by decide) (by decide))
      (fun p hp => c.writeStack p (regionSlice_inside _ _ _ (frame_valid c) (by decide : 1840 + 48 ≤ 2048) p hp))
      (8 * i) (by omega) (by change 8 * i + 8 ≤ 48; omega)

end Crypto.BlsPsi.RISCV64
