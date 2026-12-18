import Proofs.BlsG2Mul.X86StandardContext
import Proofs.BlsG2Mul.X86StandardChildren

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 5800000

namespace Crypto.BlsG2Mul.Standard.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open EthLib.Cryptography.Bls (G1 G2)
variable [BlsG2Double.X86_64.FeatureProfile]
variable {base : Val} {c : Invocation base} {s : Cpu} {q r : G2} {src dst : Slot}

structure Nested (c : Invocation base) (s : Cpu) extends Current c s where
  sp : s.regs.get .rsp = work c.cpu - 8#64
  link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true

theorem Nested.aligned (h : Nested c s) : (s.regs.get .rsp).toNat % 16 = 8 := by
  rw [h.sp,BitVec.toNat_sub]
  have hw := c.work_aligned
  change ((2^64 - 8 + (work c.cpu).toNat) % 2^64) % 16 = 8
  omega

theorem Nested.linkRegion (h : Nested c s) : BlsG2Add.X86_64.linkRegion s = childLink c.cpu := by
  change Region.mk (s.regs.get .rsp) 8 = Region.mk (childLink c.cpu).base 8
  rw [h.sp,childLink_base]

theorem link_slice (s : Cpu) : childLink s = slice (childStack s) 1976 8 := by
  unfold childLink childStack slice
  simp

theorem double_image_addr {a b : Cpu} (rip : a.rip = b.rip) (i : BlsG2Double.X86_64.Image) :
    i.addr a = i.addr b := by
  cases i <;> simp only [BlsG2Double.X86_64.Image.addr,BlsG2Double.X86_64.anchor,rip]

theorem add_image_addr {a b : Cpu} (rip : a.rip = b.rip) (i : BlsG2Add.X86_64.Image) :
    i.addr a = i.addr b := by
  cases i
  · exact rip
  · apply double_image_addr
    simp only [BlsG2Add.X86_64.doubleAnchor,rip]

end Crypto.BlsG2Mul.Standard.X86_64
