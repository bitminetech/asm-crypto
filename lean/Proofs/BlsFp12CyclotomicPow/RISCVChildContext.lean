import Proofs.BlsFp12CyclotomicPow.RISCVEntry
import Proofs.BlsFp12CyclotomicPow.X86Square

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.BlsFp12CyclotomicPow.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFp12Conjugate (slice_valid slice_inside)
open Crypto.BlsFp12Mul (whole)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFp6Mul.RISCV64 (view restricted_read8 view_mem restricted_exec)

structure ChildContext (initial actual : CPU) : Prop where
  sp : actual.reg 2#5 = (savedArea initial).base
  dst : actual.reg 10#5 = (resultRegion initial).base
  left : actual.reg 11#5 = (resultRegion initial).base
  ret : (actual.reg 1#5).toNat % 2 = 0
  grants : ∀ a : Access, a.permitted initial.mem = true → a.permitted actual.mem = true
  canonical : BlsFp12Mul.isCanonical actual.mem (resultRegion initial).base
  modulus : ∀ square : Bool, BlsFpNeg.ARM64.readWords actual.mem
    (constantRegion initial (if square then .squarePool else .multiplyPool)).base = BlsFpNeg.modulusWords
  inverse : ∀ square : Bool,
    actual.mem.read64 ((constantRegion initial (if square then .squarePool else .multiplyPool)).base + 48#64) =
      BitVec.ofNat 64 BlsFpMul.negInverse

theorem child_aligned {base : Addr} {s : CPU} (c : Invocation base) (ctx : ChildContext c.cpu s) :
    (s.reg 2#5).toNat % 16 = 0 := by
  rw [ctx.sp, savedArea_base, BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2 ^ 64),
    Nat.add_mod, c.alignedStack]
  decide

theorem transfer_read {init state : CPU} (ctx : ChildContext init state) {r : Region}
    (reads : ReadWindow r init.mem) : ReadWindow r state.mem :=
  fun i align fit => ctx.grants _ (reads i align fit)

theorem transfer_write {init state : CPU} (ctx : ChildContext init state) {r : Region}
    (writes : WriteWindow r init.mem) : WriteWindow r state.mem :=
  fun i align fit => ctx.grants _ (writes i align fit)

theorem square_image (s child : CPU) (pc : child.pc = (squareAnchor s).pc)
    (i : BlsFp12CyclotomicSquare.RISCV64.Image) :
    i.addr child = (Image.square i).address s := by
  cases i <;> simp only [BlsFp12CyclotomicSquare.RISCV64.Image.addr, Image.address,
    BlsFp12CyclotomicSquare.RISCV64.anchor, pc]
  all_goals
    first
    | exact pc
    | rename_i sub
      cases sub <;>
        simp [BlsFp2Mul.RISCV64.Image.addr, BlsFp2Add.RISCV64.Image.addr, BlsFp2Sub.RISCV64.Image.addr,
          BlsFp2MulNr.RISCV64.Image.addr, BlsFp2Add.RISCV64.calleeAddr, BlsFp2Sub.RISCV64.calleeAddr]

theorem multiply_image (s child : CPU) (pc : child.pc = (multiplyAnchor s).pc)
    (i : BlsFp12Mul.RISCV64.Image) :
    i.addr child = (Image.multiply i).address s := by
  cases i with
  | wrapper => exact pc
  | multiply sub =>
    cases sub with
    | wrapper => simp [Image.address, BlsFp12Mul.RISCV64.Image.addr, BlsFp12Mul.RISCV64.anchor,
        BlsFp6Mul.RISCV64.Image.addr, pc]
    | multiply j => cases j <;> simp [Image.address, BlsFp12Mul.RISCV64.Image.addr, BlsFp12Mul.RISCV64.anchor,
        BlsFp6Mul.RISCV64.Image.addr, BlsFp6Mul.RISCV64.anchor, BlsFp2Mul.RISCV64.Image.addr, pc]
    | addition j => cases j <;> simp [Image.address, BlsFp12Mul.RISCV64.Image.addr, BlsFp12Mul.RISCV64.anchor,
        BlsFp6Mul.RISCV64.Image.addr, BlsFp6Mul.RISCV64.anchor, BlsFp2Add.RISCV64.Image.addr,
        BlsFp2Add.RISCV64.calleeAddr, pc]
    | subtract j => cases j <;> simp [Image.address, BlsFp12Mul.RISCV64.Image.addr, BlsFp12Mul.RISCV64.anchor,
        BlsFp6Mul.RISCV64.Image.addr, BlsFp6Mul.RISCV64.anchor, BlsFp2Sub.RISCV64.Image.addr,
        BlsFp2Sub.RISCV64.calleeAddr, pc]
    | nonresidue j => cases j <;> simp [Image.address, BlsFp12Mul.RISCV64.Image.addr, BlsFp12Mul.RISCV64.anchor,
        BlsFp6Mul.RISCV64.Image.addr, BlsFp6Mul.RISCV64.anchor, BlsFp2MulNr.RISCV64.Image.addr, pc]
  | addition sub =>
    cases sub <;> simp [Image.address, BlsFp12Mul.RISCV64.Image.addr, BlsFp12Mul.RISCV64.anchor,
      BlsFp6Add.RISCV64.Image.addr, BlsFp6Add.RISCV64.calleeAddr, pc]
  | subtract sub =>
    cases sub <;> simp [Image.address, BlsFp12Mul.RISCV64.Image.addr, BlsFp12Mul.RISCV64.anchor,
      BlsFp6Sub.RISCV64.Image.addr, BlsFp6Sub.RISCV64.calleeAddr, pc]
  | rotation sub =>
    cases sub with
    | wrapper => simp [Image.address, BlsFp12Mul.RISCV64.Image.addr, BlsFp12Mul.RISCV64.anchor, pc]
    | child leaf =>
      cases leaf <;> simp [Image.address, BlsFp12Mul.RISCV64.Image.addr, BlsFp12Mul.RISCV64.anchor,
        BlsFp6MulV.RISCV64.calleeAddr, BlsFp2MulNr.RISCV64.Image.addr, pc]

theorem child_code {base : Addr} (c : Invocation base) {s : CPU} (loaded : Placed c.cpu s)
    (i : Image) (scope : BorrowScope)
    (held : ∀ p, (text c.cpu i).Contains p → scope.protected p) :
    Crypto.P256.ModAdd.RISCV64.Linked.Loaded i.bytes (i.address c.cpu) (view scope s).mem ∧
    (view scope s).mem.canExec (i.address c.cpu) (byteLength i.bytes + 2) = true := by
  refine ⟨?_, ?_⟩
  · intro j fits
    change UInt8.ofBitVec ((BlsFp6Mul.RISCV64.restrictMem scope s.mem).read8
      (i.address c.cpu + BitVec.ofNat 64 j)) = _
    rw [restricted_read8]
    exact loaded.image i j fits
  · exact (restricted_exec fun j fits => held _ (caller_region_contains_offset _ (c.codeValid i) j fits)).trans
      (loaded.execute i)

end Crypto.BlsFp12CyclotomicPow.RISCV64
