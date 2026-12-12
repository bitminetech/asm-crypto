import Proofs.KzgRootsOfUnity.Qualified.RISCVProduct
import Proofs.KzgRootsOfUnity.Qualified.RISCVFirstValue

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion_slice disjoint_subsets)
open Crypto.ARM64.Imported (caller_region_read caller_region_write)
open Crypto.Kzg.FrMul.RISCV64
  (Footprints Inputs CallGrants stackRegion leftRegion rightRegion resultRegion constantRegion savedStack poolAddress
    load_limbs_outside read_outside_stack)
open Crypto.Kzg.FrInverse (encodeValue encoded_canonical)
open Crypto.Kzg.FrPow.RISCV64 (block_read_same)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Poly1305.RISCV64 (aligned_add)

def productStack (s : CPU) := regionSlice (stackArea s) 208 80
def localPoint (s : CPU) : Region := ⟨locals s + 32#64, 32⟩

private theorem local_product_stack (s : CPU) :
    (⟨locals s - 80#64, 80⟩ : Region) = productStack s := by
  unfold productStack stackArea
  rw [stackRegion_slice _ _ _ _ (by decide)]
  change (⟨s.reg 2#5 - 192#64 - 80#64, 80⟩ : Region) = _
  rw [BitVec.sub_sub]
  rfl

private theorem region_read (m : Arm64.Memory) (r : Region) (extent : r.Valid)
    (rAlign : r.base.toNat % 8 = 0) (grant : ∀ p, r.Contains p → m.canRead p 1 = true)
    (off : Nat) (aligned : off % 8 = 0) (fits : off + 8 ≤ r.bytes) :
    (Access.read (r.base + BitVec.ofNat 64 off) .double).permitted m = true := by
  have align : (r.base + BitVec.ofNat 64 off).toNat % 8 = 0 := by
    apply add_aligned_8 rAlign
    rw [BitVec.toNat_ofNat]
    omega
  simp only [Crypto.RISCV64.Access.permitted, Crypto.RISCV64.Width.bytes, align, beq_self_eq_true, Bool.true_and]
  exact caller_region_read m r extent grant off 8 fits

private theorem region_write (m : Arm64.Memory) (r : Region) (extent : r.Valid)
    (rAlign : r.base.toNat % 8 = 0) (grant : ∀ p, r.Contains p → m.canWrite p 1 = true)
    (off : Nat) (aligned : off % 8 = 0) (fits : off + 8 ≤ r.bytes) :
    (Access.write (r.base + BitVec.ofNat 64 off) .double).permitted m = true := by
  have align : (r.base + BitVec.ofNat 64 off).toNat % 8 = 0 := by
    apply add_aligned_8 rAlign
    rw [BitVec.toNat_ofNat]
    omega
  simp only [Crypto.RISCV64.Access.permitted, Crypto.RISCV64.Width.bytes, align, beq_self_eq_true, Bool.true_and]
  exact caller_region_write m r extent grant off 8 fits

set_option maxHeartbeats 2300000 in
theorem product_data {base : Addr} {s g t : CPU} {order i : Nat} (c : ScopedInvocation base s order)
    {events : List (List Access)} (walk : LinkedReplay base s events t)
    (args : ProductArgs base g t i) (sp : g.reg 2#5 = locals s) (pointer : g.reg 9#5 = s.reg 11#5)
    (more : i < order)
    (point : (readLimbs t.mem (localPoint s).base).value = encodeValue (root order)) :
    ProductData base t := by
  let stack := stackRegion t
  let previous := leftRegion t
  let w := rightRegion t
  let dest := resultRegion t
  let pool := constantRegion t
  have stackPlace : stack = productStack s := by
    change (⟨t.reg 2#5 - 80#64, 80⟩ : Region) = _
    rw [args.stack, sp]
    exact local_product_stack s
  have previousPlace : previous = element (s.reg 11#5) (i - 1) := by
    change (⟨t.reg 10#5, 32⟩ : Region) = _
    rw [args.previous, pointer]
    rfl
  have destPlace : dest = element (s.reg 11#5) i := by
    change (⟨t.reg 12#5, 32⟩ : Region) = _
    rw [args.dest, pointer]
    rfl
  have wPlace : w = localPoint s := by
    change (⟨t.reg 11#5, 32⟩ : Region) = _
    rw [args.root, sp]
    rfl
  have poolPlace : pool = multiplyPool base := by
    change (⟨t.pc + BitVec.ofNat 64 Crypto.Kzg.FrMul.riscvModulusOffset, 40⟩ : Region) = _
    rw [args.pc]
    rfl
  have stackValid : stack.Valid := by
    rw [stackPlace]
    exact regionSlice_valid _ _ _ c.stack_valid (by change 208 + 80 ≤ 480; decide)
  have stackIn : ∀ p, stack.Contains p → (stackArea s).Contains p := by
    rw [stackPlace]
    exact regionSlice_inside _ _ _ c.stack_valid (by change 208 + 80 ≤ 480; decide)
  have wValid : w.Valid := by
    rw [wPlace, localPoint, point_slice]
    exact regionSlice_valid _ _ _ c.stack_valid (by change 320 + 32 ≤ 480; decide)
  have wIn : ∀ p, w.Contains p → (stackArea s).Contains p := by
    rw [wPlace, localPoint, point_slice]
    exact regionSlice_inside _ _ _ c.stack_valid (by change 320 + 32 ≤ 480; decide)
  have poolListed : pool ∈ constants base s := by rw [poolPlace]; simp [constants]
  have destIn : ∀ p, dest.Contains p → (tableArea s order).Contains p := by
    rw [destPlace]
    exact fun _ h => element_contains c.tableValid more h
  have previousIn : ∀ p, previous.Contains p → (tableArea s order).Contains p := by
    rw [previousPlace]
    exact fun _ h => element_contains c.tableValid (by omega) h
  have shapes : Footprints t := {
    stack := stackValid
    result := by change dest.Valid; rw [destPlace]; exact element_valid c.tableValid more
    left := by change previous.Valid; rw [previousPlace]; exact element_valid c.tableValid (by omega)
    right := wValid
    constants := c.poolValid _ poolListed
    resultSeparate := disjoint_subsets c.stackTable stackIn destIn
    leftSeparate := disjoint_subsets c.stackTable stackIn previousIn
    rightSeparate := by
      change stack.Disjoint w
      rw [stackPlace, wPlace, localPoint, point_slice]
      exact regionSlices_disjoint _ _ _ _ _ c.stack_valid (by decide) (by change 320 + 32 ≤ 480; decide)
    constantsSeparate := disjoint_subsets (c.stackPool _ poolListed) stackIn (fun _ h => h)
  }
  have modulus := block_read_same pool shapes.constants (by change 32 ≤ 40; decide) (c.pool_cell walk poolListed)
  have inv := c.pool_word walk poolListed 32 (by change 32 + 8 ≤ 40; decide)
  have unchanged := load_limbs_outside t shapes.stack pool shapes.constants shapes.constantsSeparate (by change 32 ≤ 40; decide)
  have stable := read_outside_stack t shapes.stack pool shapes.constants shapes.constantsSeparate 32 (by change 32 + 8 ≤ 40; decide)
  have kept := load_limbs_outside t shapes.stack w shapes.right shapes.rightSeparate (by change 32 ≤ 32; decide)
  have mulAlign : (multiplyBase base).toNat % 8 = 0 := add_aligned_8 c.codeAligned (by decide +kernel)
  have linkage : t.reg 1#5 &&& ~~~(1 : Addr) = t.reg 1#5 := by
    have align : (t.reg 1#5).toNat % 2 = 0 := by
      rw [args.link, BitVec.toNat_add]
      change ((base.toNat + 208) % 2 ^ 64) % 2 = 0
      have := c.codeAligned
      omega
    exact Crypto.Poly1305.RISCV64.align_link _ align
  have grants : CallGrants t := by
    have slotAlign : stack.base.toNat % 8 = 0 := by
      change (t.reg 2#5 - 80#64).toNat % 8 = 0
      rw [args.stack, sp, BitVec.sub_eq_add_neg]
      apply add_aligned_8 _ (by decide +kernel)
      have := locals_aligned c.toInvocation
      omega
    have pointAlign : w.base.toNat % 8 = 0 := by
      rw [wPlace]
      apply add_aligned_8 _ (by decide)
      have := locals_aligned c.toInvocation
      omega
    have poolAlign : pool.base.toNat % 8 = 0 := by
      rw [poolPlace]
      exact add_aligned_8 mulAlign (by decide +kernel)
    have tableAlign (j : Nat) : (element (s.reg 11#5) j).base.toNat % 8 = 0 := by
      apply add_aligned_8 c.tableAlign
      rw [BitVec.toNat_ofNat]
      omega
    have leftAlign : previous.base.toNat % 8 = 0 := by rw [previousPlace]; exact tableAlign _
    have outAlign : dest.base.toNat % 8 = 0 := by rw [destPlace]; exact tableAlign _
    refine ⟨region_read _ previous shapes.left leftAlign (fun p h => walk.keeps_readable p 1 (c.tableRead p (previousIn p h))),
      region_read _ w shapes.right pointAlign (fun p h => walk.keeps_readable p 1 (c.stackRead p (wIn p h))),
      region_read _ pool shapes.constants poolAlign (fun p h => walk.keeps_readable p 1 (c.poolRead _ poolListed p h)),
      region_write _ dest shapes.result outAlign (fun p h => (walk.keeps_writable p 1).trans (c.tableWrite p (destIn p h))),
      ?_, ?_⟩
    · intro off al fit
      exact region_read _ stack shapes.stack slotAlign (fun p h => walk.keeps_readable p 1 (c.stackRead p (stackIn p h)))
        off al (by change off + 8 ≤ 80; omega)
    · intro off al fit
      exact region_write _ stack shapes.stack slotAlign (fun p h => (walk.keeps_writable p 1).trans (c.stackWrite p (stackIn p h)))
        off al (by change off + 8 ≤ 80; omega)
  refine ⟨args.pc, walk.keeps_code c.code, ?_, shapes, ?_, grants, linkage⟩
  · constructor
    · change (multiplyBase base).toNat % 2 = 0
      omega
    · unfold Arm64.Memory.canExec
      rw [Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm walk.keeps_permission (·.x)]
      apply (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr
      intro j within
      exact (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp (c.exec .multiply) j (by
        change j < Crypto.Keccak256.byteLength Routine.multiply.bytes + 2
        omega)
  · constructor
    · change readLimbs _ pool.base = _
      rw [unchanged, modulus, poolPlace]
      exact c.modulus
    · change (Crypto.Kzg.FrMul.RISCV64.savedMemory t).read64 (pool.base + 32#64) = _
      rw [show 32#64 = BitVec.ofNat 64 32 from rfl, stable, inv, poolPlace]
      exact c.inverse
    · change (readLimbs _ w.base).value < _
      rw [kept, wPlace, point]
      exact encoded_canonical _

end Crypto.Kzg.RootsOfUnity.Qualified.RISCV64
