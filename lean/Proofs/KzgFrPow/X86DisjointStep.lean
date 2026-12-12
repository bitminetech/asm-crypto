import Proofs.KzgFrPow.X86RoundResources
import Proofs.KzgFrPow.X86SquareWords

namespace Crypto.Kzg.FrPow.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open EthLib.Cryptography.Bls (Fr)

attribute [local irreducible] ProductSite.callee ProductSite.result

theorem RoundProductReady.square_keeps_acc {base : Val} {auth : Authority} {s : Cpu}
    (ready : RoundProductReady .square base auth s) (shape : RoundMemory base auth s) :
    readLimbs (ProductSite.square.result s).mem (accumulator (ProductSite.square.result s)) =
      readLimbs s.mem (accumulator s) := by
  have scratch : (productScratch s).Disjoint (localAccumulator s) :=
    regionSlices_disjoint _ 0 40 48 32 shape.span (by decide) (by change 80 ≤ 144; decide)
  have link := shape.call_separate_left
  have separate : (localAccumulator s).Disjoint (localTemporary s) :=
    regionSlices_disjoint _ 48 32 112 32 shape.span (by decide) (by change 144 ≤ 144; decide)
  have read (off : Nat) (fits : off + 8 ≤ 32) :
      (byteView (ProductSite.square.result s).mem).read64 ((localAccumulator s).base + BitVec.ofNat 64 off) =
      (byteView s.mem).read64 ((localAccumulator s).base + BitVec.ofNat 64 off) := by
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hit := caller_region_contains_offset (localAccumulator s) shape.acc_extent (off + j.val)
      (by change off + j.val < 32; have := j.isLt; omega)
    exact ready.product_frame shape.span _ (fun h => scratch _ ⟨h, hit⟩)
      (fun h => link _ ⟨h, hit⟩) (fun h => separate _ ⟨hit, h⟩)
  have ptr : accumulator (ProductSite.square.result s) = (localAccumulator s).base :=
    ready.retire_registers.2.stack.trans (local_acc_address s).symm
  rw [ptr, show accumulator s = _ from (local_acc_address s).symm]
  have low := read 0 (by decide)
  simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at low
  simp only [readLimbs, low, read 8 (by decide), read 16 (by decide), read 24 (by decide)]

theorem RoundResources.product_numeric {e : ExponentWords} {base : Val} {auth : Authority} {s : Cpu}
    (res : RoundResources base auth s e) (site : ProductSite)
    (pc : s.rip = base + BitVec.ofNat 64 site.offset) (a b : Fr)
    (left : (readLimbs s.mem (s.regs.get .rsp + BitVec.ofNat 64 site.left)).value = encodeValue a)
    (right : (readLimbs s.mem (s.regs.get .rsp + BitVec.ofNat 64 site.right)).value = encodeValue b) :
    (readLimbs (site.result s).mem ((site.result s).regs.get .rsp + BitVec.ofNat 64 site.output)).value = encodeValue (a * b) := by
  have ready := res.product site pc
  have regions := site.regions (site.enter pc res.live ready.target)
  exact ready.output_value res.memory.call_extent (regions.left.symm ▸ res.memory.call_separate_input site)
    (regions.right.symm ▸ res.memory.call_separate_right site) a b left right

end Crypto.Kzg.FrPow.X86_64
