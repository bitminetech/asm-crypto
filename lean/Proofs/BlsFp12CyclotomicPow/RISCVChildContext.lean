import Proofs.BlsFp12CyclotomicPow.RISCVContext
import Proofs.BlsFp12CyclotomicPow.RISCVPlatform
import Proofs.BlsFp12CyclotomicSquareStandard.RISCVShortBounds
import Proofs.BlsFp12MulStandard.RISCVAmbient

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

namespace Crypto.BlsFp12CyclotomicPow.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort (RAMWindow ChunkCodePlacement)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.BlsFpPow.RISCV64.Standard (Window)
open Crypto.BlsFp12CyclotomicSquareStandard.RISCV64 (read_bytes write_bytes)
open Crypto.ARM64.Imported (caller_region_contains_offset)

structure ChildContext (start child : CPU) : Prop where
  ctx : Context start child
  sp : child.reg 2#5 = (scratch start).base
  link : (child.reg 1#5).toNat % 2 = 0

theorem child_aligned {base : Addr} {s : CPU} (c : Invocation base) (ctx : ChildContext c.cpu s) :
    (s.reg 2#5).toNat % 16 = 0 := by
  rw [ctx.sp, scratch_base, BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64), Nat.add_mod, c.alignedStack]
  decide

theorem child_available {base : Addr} {child : CPU} (c : Invocation base) (h : ChildContext c.cpu child) :
    3104 ≤ (child.reg 2#5).toNat := by
  rw [h.sp,scratch_base,BitVec.toNat_sub]
  have room := c.stackAvailable
  have small := (c.cpu.reg 2#5).isLt
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

theorem scratch_inside {base : Addr} (c : Invocation base) (p : Addr) :
    (scratch c.cpu).Contains p → (stack c.cpu).Contains p :=
  slice_inside _ 3104 576 c.stackValid (by change _ ≤ 3728; decide) (by decide) p

theorem scratch_window {base : Addr} (c : Invocation base) : Window (scratch c.cpu) := by
  refine ⟨slice_valid _ 3104 576 c.stackValid (by change _ ≤ 3728; decide) (by decide),?_,
    c.stackRAM.offset (k := 3104) (size := 576) (by decide) (by decide)⟩
  rw [scratch_base,BitVec.toNat_sub,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),Nat.add_mod]
  have a := c.alignedStack
  rw [show (c.cpu.reg 2#5).toNat % 8 = 0 by omega]
  decide

theorem constant_window {base : Addr} (c : Invocation base) (i : Constant) : Window (constantRegion c.cpu i) :=
  ⟨c.constantsValid i,c.constantsAligned i,c.constantsRAM i⟩

theorem Context.byte_read {s t : CPU} (ctx : Context s t) {r : Region} (v : r.Valid)
    (sz : r.bytes % 8 = 0) (g : ReadWindow r s.mem) (p : Addr) (h : r.Contains p) : t.mem.canRead p 1 = true :=
  read_bytes v sz (fun o a b => ctx.grants _ (g o a b)) p h

theorem Context.byte_write {s t : CPU} (ctx : Context s t) {r : Region} (v : r.Valid)
    (sz : r.bytes % 8 = 0) (g : WriteWindow r s.mem) (p : Addr) (h : r.Contains p) : t.mem.canWrite p 1 = true :=
  write_bytes v sz (fun o a b => ctx.grants _ (g o a b)) p h

theorem constant_read {base : Addr} (c : Invocation base) {child : CPU} (ctx : Context c.cpu child) (i : Constant) (p : Addr) :
    (constantRegion c.cpu i).Contains p → child.mem.canRead p 1 = true := by
  apply ctx.byte_read (c.constantsValid i) _ (c.readConstants i)
  cases i <;> try (rename_i op; cases op)
  all_goals try (rename_i b; cases b)
  all_goals first | (change 48 % 8 = 0; decide) | (change 56 % 8 = 0; decide)

theorem square_image (s child : CPU) (pc : child.pc = (squareAnchor s).pc)
    (i : BlsFp12CyclotomicSquareStandard.RISCV64.Image) :
    i.address child = (Image.square i).address s := by
  cases i <;> try (rename_i u; cases u)
  all_goals simp only [Image.address,BlsFp12CyclotomicSquareStandard.RISCV64.Image.address,
    BlsFp12CyclotomicSquareStandard.RISCV64.anchor,BlsFp2MulStandard.RISCV64.Image.addr,
    BlsFp2AddStandard.RISCV64.ImageId.addr,BlsFp2SubStandard.RISCV64.ImageId.addr,
    BlsFp2MulNrStandard.RISCV64.ImageId.addr,pc]

theorem multiply_image (s child : CPU) (pc : child.pc = (multiplyAnchor s).pc)
    (i : BlsFp12MulStandard.RISCV64.Image) :
    i.address child = (Image.multiply i).address s := by
  cases i with
  | wrapper => exact pc
  | multiply i =>
    exact BlsFp12MulStandard.RISCV64.multiply_image (origin := multiplyAnchor s)
      (s := BlsFp12MulStandard.RISCV64.anchor child BlsFp12MulStandard.riscvMulDelta)
      (by simp only [BlsFp12MulStandard.RISCV64.anchor,pc]) i
  | subtract i =>
    exact BlsFp12MulStandard.RISCV64.subtract_image (origin := multiplyAnchor s)
      (s := BlsFp12MulStandard.RISCV64.anchor child BlsFp12MulStandard.riscvSubDelta)
      (by simp only [BlsFp12MulStandard.RISCV64.anchor,pc]) i
  | add i =>
    exact BlsFp12MulStandard.RISCV64.add_image (origin := multiplyAnchor s)
      (s := BlsFp12MulStandard.RISCV64.anchor child BlsFp12MulStandard.riscvAddDelta)
      (by simp only [BlsFp12MulStandard.RISCV64.anchor,pc]) i
  | rotate i =>
    cases i <;> try (rename_i j; cases j)
    all_goals simp only [Image.address, BlsFp12MulStandard.RISCV64.Image.address,
      BlsFp12MulStandard.RISCV64.rotateAnchor, BlsFp12MulStandard.RISCV64.anchor,
      BlsFp2MulNrStandard.RISCV64.ImageId.addr,pc]

end Crypto.BlsFp12CyclotomicPow.RISCV64
