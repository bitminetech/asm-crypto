import Proofs.KzgRootsOfUnity.Qualified.RISCVPrepare

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.Kzg.FrFromU64.RISCV64 (Image)
open Crypto.Kzg.FrPow.RISCV64 (block_read_same)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)

private def rootRoutine : Image → Routine
  | .canonical => .generator
  | .multiply => .multiply

theorem generator_multiply_base (base : Addr) :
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
    (c : ScopedInvocation base entry order) (ready : Prepared base entry s order) :
    ∃ args : Crypto.Kzg.FrFromU64.RISCV64.Invocation (fromU64Base base),
      args.cpu = s := by
  obtain ⟨_, _, path⟩ := ready.path
  let frame := Crypto.Kzg.FrFromU64.RISCV64.stackRegion s
  let dest := Crypto.Kzg.FrFromU64.RISCV64.outputRegion s
  let radix := generatorRadix base
  let pool := Crypto.Kzg.FrFromU64.RISCV64.constantRegion (fromU64Base base)
  let input := Crypto.Kzg.FrFromU64.RISCV64.inputRegion s
  have framePlace : frame = regionSlice (stackArea entry) 64 224 := by
    change (⟨s.reg 2#5 - 224#64, 224⟩ : Region) = _
    rw [ready.stack]
    exact generator_stack_slice entry
  have inputPlace : input = regionSlice (stackArea entry) 352 8 := by
    change (⟨s.reg 10#5, 8⟩ : Region) = _
    rw [ready.source]
    have address : locals entry + 64#64 = (stackArea entry).base + 352#64 := by
      have h : (stackArea entry).base + 288#64 = locals entry := congrArg Region.base (exponent_slice entry).symm
      rw [← h, BitVec.add_assoc]
      rfl
    rw [address]
    rfl
  have orderPos : 0 < order := by
    obtain ⟨k, _, _, rfl⟩ := c.validOrder
    exact Nat.two_pow_pos k
  have destPlace : dest = element (entry.reg 11#5) 0 := by
    change (⟨s.reg 11#5, 32⟩ : Region) = _
    rw [ready.dest]
    simp [element, outputRegion, regionSlice]
  have poolPlace : pool = multiplyPool base := by
    unfold pool Crypto.Kzg.FrFromU64.RISCV64.constantRegion multiplyPool
    rw [generator_multiply_base]
  have radixListed : radix ∈ constants base entry := by simp [radix, constants]
  have poolListed : pool ∈ constants base entry := by rw [poolPlace]; simp [constants]
  have stackInside : ∀ p, frame.Contains p → (stackArea entry).Contains p := by
    rw [framePlace]
    exact regionSlice_inside _ _ _ c.stack_valid (by change 64 + 224 ≤ 480; decide)
  have inputInside : ∀ p, input.Contains p → (stackArea entry).Contains p := by
    rw [inputPlace]
    exact regionSlice_inside _ _ _ c.stack_valid (by change 352 + 8 ≤ 480; decide)
  have outputInside : ∀ p, dest.Contains p → (tableArea entry order).Contains p := by
    rw [destPlace]
    exact fun _ h => element_contains c.tableValid orderPos h
  have inputStack : frame.Disjoint input := by
    rw [framePlace, inputPlace]
    exact regionSlices_disjoint _ _ _ _ _ c.stack_valid (by decide) (by change 352 + 8 ≤ 480; decide)
  have outputStack : frame.Disjoint dest :=
    disjoint_subsets c.stackTable stackInside outputInside
  have inputOutput : input.Disjoint dest :=
    disjoint_subsets c.stackTable inputInside outputInside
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
    stackAlign := by rw [ready.stack]; exact locals_aligned c.toInvocation
    returnAlign := by
      rw [ready.link]
      rw [BitVec.toNat_add]
      change ((base.toNat + 142) % 2 ^ 64) % 2 = 0
      have align := c.codeAligned
      omega
    radixAlign := add_aligned_8 alignedGenerator (by decide +kernel)
    inputAlign := by
      change (s.reg 10#5).toNat % 8 = 0
      rw [ready.source]
      apply add_aligned_8 _ (by decide)
      have := locals_aligned c.toInvocation
      omega
    outputAlign := ?_
    constantAlign := ?_
    stackRoom := by rw [ready.stack]; have := locals_available c.toInvocation; omega
    stackValid := by
      change frame.Valid
      rw [framePlace]
      exact regionSlice_valid _ _ _ c.stack_valid (by change 64 + 224 ≤ 480; decide)
    inputValid := by
      change input.Valid
      rw [inputPlace]
      exact regionSlice_valid _ _ _ c.stack_valid (by change 352 + 8 ≤ 480; decide)
    radixValid := c.poolValid _ radixListed
    outputValid := by
      change dest.Valid
      rw [destPlace]
      exact element_valid c.tableValid orderPos
    constantValid := c.poolValid _ poolListed
    stackInput := inputStack
    outputInput := fun p h => inputOutput p ⟨h.2, h.1⟩
    stackRadix := disjoint_subsets (c.stackPool _ radixListed) stackInside (fun _ h => h)
    stackOutput := outputStack
    scopeSeparated := ?_
    readInput := fun p h => path.keeps_readable p 1 (c.stackRead p (inputInside p h))
    readRadix := fun p h => path.keeps_readable p 1 (c.poolRead _ radixListed p h)
    readConstants := fun p h => path.keeps_readable p 1 (c.poolRead _ poolListed p h)
    readStack := fun p h => path.keeps_readable p 1 (c.stackRead p (stackInside p h))
    writeStack := fun p h => (path.keeps_writable p 1).trans (c.stackWrite p (stackInside p h))
    writeOutput := fun p h => (path.keeps_writable p 1).trans (c.tableWrite p (outputInside p h))
    radix := by
      change (readLimbs s.mem radix.base).value = _
      rw [radixStable]
      exact c.radix
    constants := ?_
    inverse := ?_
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
  · change (s.reg 11#5).toNat % 8 = 0
    rw [ready.dest]
    exact c.tableAlign
  · change pool.base.toNat % 8 = 0
    rw [poolPlace]
    exact add_aligned_8 alignedMultiply (by decide +kernel)
  · intro p shared exclusive
    rcases shared with ⟨img, hit⟩ | hit | hit | hit
    · rw [generator_code_area] at hit
      exact exclusive.elim (fun o => c.tableCode _ p ⟨outputInside p o, hit⟩)
        (fun f => c.stackCode _ p ⟨stackInside p f, hit⟩)
    · exact exclusive.elim (fun o => c.tablePool _ poolListed p ⟨outputInside p o, hit⟩)
        (fun f => c.stackPool _ poolListed p ⟨stackInside p f, hit⟩)
    · exact exclusive.elim (fun o => c.tablePool _ radixListed p ⟨outputInside p o, hit⟩)
        (fun f => c.stackPool _ radixListed p ⟨stackInside p f, hit⟩)
    · exact exclusive.elim (fun o => inputOutput p ⟨hit, o⟩) (fun f => inputStack p ⟨f, hit⟩)
  · change readLimbs s.mem pool.base = _
    rw [poolStable, poolPlace]
    exact c.modulus
  · change s.mem.read64 (pool.base + 32#64) = _
    rw [show (32#64 : Addr) = BitVec.ofNat 64 32 from rfl,
      c.pool_word path poolListed 32 (by change 32 + 8 ≤ 40; decide), poolPlace]
    exact c.inverse

end Crypto.Kzg.RootsOfUnity.Qualified.RISCV64
