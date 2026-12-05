import Proofs.KzgRootsOfUnity.RISCVPrepare

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.Kzg.FrFromU64.RISCV64 (Image)
open Crypto.Kzg.FrInverse.RISCV64 (block_read_same)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)

private def rootRoutine : Image → Routine
  | .canonical => .generator
  | .multiply => .multiply

private theorem generator_multiply_base (base : Addr) :
    Crypto.Kzg.FrFromU64.RISCV64.multiplyBase (fromU64Base base) = multiplyBase base := by
  rw [Crypto.Kzg.FrFromU64.RISCV64.multiplyBase, fromU64Base, multiplyBase, BitVec.add_assoc]
  rfl

private theorem generator_image_place (base : Addr) (i : Image) :
    i.address (fromU64Base base) = (rootRoutine i).address base := by
  cases i
  · rfl
  · exact generator_multiply_base base

private theorem generator_code_area (base : Addr) (i : Image) :
    Crypto.Kzg.FrFromU64.RISCV64.imageRegion (fromU64Base base) i = codeArea base (rootRoutine i) := by
  cases i
  · rfl
  · unfold Crypto.Kzg.FrFromU64.RISCV64.imageRegion codeArea
    rw [generator_image_place]
    rfl

set_option maxHeartbeats 1600000 in
theorem generator_invocation {base : Addr} {entry s : CPU} {order : Nat}
    (c : Invocation base entry order) (ready : Prepared base entry s order) :
    ∃ args : Crypto.Kzg.FrFromU64.RISCV64.Invocation (fromU64Base base) (fun _ => scope base entry order),
      args.cpu = s := by
  obtain ⟨_, _, path, _⟩ := ready.path
  let frame := Crypto.Kzg.FrFromU64.RISCV64.stackRegion s
  let dest := Crypto.Kzg.FrFromU64.RISCV64.outputRegion s
  let radix := generatorRadix base
  let pool := Crypto.Kzg.FrFromU64.RISCV64.constantRegion (fromU64Base base)
  have framePlace : frame = regionSlice (stackArea entry) 32 224 := by
    change (⟨s.reg 2#5 - 224#64, 224⟩ : Region) = _
    rw [ready.stack]
    exact generator_stack_slice entry
  have destPlace : dest = regionSlice (stackArea entry) 288 32 := by
    change (⟨s.reg 10#5, 32⟩ : Region) = _
    rw [ready.dest]
    exact point_slice entry
  have poolPlace : pool = multiplyPool base := by
    unfold pool Crypto.Kzg.FrFromU64.RISCV64.constantRegion multiplyPool
    rw [generator_multiply_base]
  have radixListed : radix ∈ constants base := by simp [radix, constants]
  have poolListed : pool ∈ constants base := by rw [poolPlace]; simp [constants]
  have stackInside : ∀ p, frame.Contains p → (stackArea entry).Contains p := by
    rw [framePlace]
    exact regionSlice_inside _ _ _ c.stack_valid (by change 32 + 224 ≤ 432; decide)
  have outputInside : ∀ p, dest.Contains p → (stackArea entry).Contains p := by
    rw [destPlace]
    exact regionSlice_inside _ _ _ c.stack_valid (by change 288 + 32 ≤ 432; decide)
  have alignedGenerator : (fromU64Base base).toNat % 8 = 0 := add_aligned_8 c.codeAligned (by decide +kernel)
  have alignedMultiply : (multiplyBase base).toNat % 8 = 0 := add_aligned_8 c.codeAligned (by decide +kernel)
  have radixStable := block_read_same radix (c.poolValid _ radixListed) (by change 32 ≤ 32; decide) (c.pool_cell path radixListed)
  have poolStable := block_read_same pool (c.poolValid _ poolListed) (by change 32 ≤ 40; decide) (c.pool_cell path poolListed)
  have code := path.keeps_code c.code
  refine ⟨{
    cpu := s
    pc := ready.pc
    image := ?_
    imageValid := fun i => (generator_code_area base i).symm ▸ c.codeValid (rootRoutine i)
    executable := ?_
    codeAlign := by omega
    multiplyAlign := by rw [generator_multiply_base]; omega
    stackAlign := by rw [ready.stack]; exact locals_aligned c
    returnAlign := by
      rw [ready.link]
      have h := add_aligned_8 c.codeAligned (b := 0x88#64) (by decide)
      omega
    radixAlign := add_aligned_8 alignedGenerator (by decide +kernel)
    outputAlign := ?_
    constantAlign := ?_
    stackRoom := by rw [ready.stack]; have := locals_available c; omega
    stackValid := by
      change frame.Valid
      rw [framePlace]
      exact regionSlice_valid _ _ _ c.stack_valid (by change 32 + 224 ≤ 432; decide)
    radixValid := c.poolValid _ radixListed
    outputValid := by
      change dest.Valid
      rw [destPlace]
      exact regionSlice_valid _ _ _ c.stack_valid (by change 288 + 32 ≤ 432; decide)
    constantValid := c.poolValid _ poolListed
    stackRadix := disjoint_subsets (c.stackPool _ radixListed) stackInside (fun _ h => h)
    stackOutput := by
      change frame.Disjoint dest
      rw [framePlace, destPlace]
      exact regionSlices_disjoint _ _ _ _ _ c.stack_valid (by decide) (by change 288 + 32 ≤ 432; decide)
    scopeSeparated := ?_
    readRadix := fun p h => path.keeps_readable p 1 (c.poolRead _ radixListed p h)
    readConstants := fun p h => path.keeps_readable p 1 (c.poolRead _ poolListed p h)
    readStack := fun p h => path.keeps_readable p 1 (c.stackRead p (stackInside p h))
    writeStack := fun p h => (path.keeps_writable p 1).trans (c.stackWrite p (stackInside p h))
    writeOutput := fun p h => (path.keeps_writable p 1).trans (c.stackWrite p (outputInside p h))
    radix := by
      change (readLimbs s.mem radix.base).value = _
      rw [radixStable]
      exact c.radix
    constants := ?_
    inverse := ?_
    permissionScope := c.permissions.preserved path.keeps_permission
  }, rfl⟩
  · intro i
    have h := code.bytes (rootRoutine i)
    cases i
    · exact h
    · simpa only [Image.address, generator_multiply_base] using h
  · intro i
    have placed := congrArg Region.base (generator_code_area base i)
    have bytes := congrArg Region.bytes (generator_code_area base i)
    change s.mem.canExec (Crypto.Kzg.FrFromU64.RISCV64.imageRegion (fromU64Base base) i).base
      (Crypto.Kzg.FrFromU64.RISCV64.imageRegion (fromU64Base base) i).bytes = true
    rw [placed, bytes]
    have permissions := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm path.keeps_permission (·.x)
      (codeArea base (rootRoutine i)).base (codeArea base (rootRoutine i)).bytes
    unfold Arm64.Memory.canExec
    rw [permissions]
    exact c.exec (rootRoutine i)
  · change (s.reg 10#5).toNat % 8 = 0
    rw [ready.dest]
    apply add_aligned_8 _ (by decide +kernel)
    have := locals_aligned c
    omega
  · change pool.base.toNat % 8 = 0
    rw [poolPlace]
    exact add_aligned_8 alignedMultiply (by decide +kernel)
  · intro p shared exclusive
    have member : (stackArea entry).Contains p :=
      exclusive.elim (outputInside p) (stackInside p)
    rcases shared with ⟨img, hit⟩ | hit | hit
    · rw [generator_code_area] at hit
      exact c.stackCode _ p ⟨member, hit⟩
    · exact c.stackPool _ poolListed p ⟨member, hit⟩
    · exact c.stackPool _ radixListed p ⟨member, hit⟩
  · change readLimbs s.mem pool.base = _
    rw [poolStable, poolPlace]
    exact c.modulus
  · change s.mem.read64 (pool.base + 32#64) = _
    rw [show (32#64 : Addr) = BitVec.ofNat 64 32 from rfl,
      c.pool_word path poolListed 32 (by change 32 + 8 ≤ 40; decide), poolPlace]
    exact c.inverse

end Crypto.Kzg.RootsOfUnity.RISCV64
