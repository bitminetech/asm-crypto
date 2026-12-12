import Proofs.KzgRootsOfUnity.Qualified.X86Prepare

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.ARM64.Imported (caller_region_contains_offset address_reconstruct)
open Crypto.Kzg.FrMul.X86_64 (constantWord correctionConstants)
open Crypto.Kzg.FrMul (pack negInverse)
open Crypto.P256.ModAdd.X86_64 (readLimbs)

private theorem add_aligned_8 {base delta : Val} (a : base.toNat % 8 = 0) (b : delta.toNat % 8 = 0) :
    (base + delta).toNat % 8 = 0 := by
  rw [BitVec.toNat_add]
  omega

private theorem generator_multiply_base (base : Val) :
    Crypto.Kzg.FrFromU64.X86_64.multiplyBase (fromU64Base base) = multiplyBase base := by
  rw [Crypto.Kzg.FrFromU64.X86_64.multiplyBase, fromU64Base, multiplyBase, BitVec.add_assoc]
  rfl

private theorem code_rights {a : Authority} {base p : Val} {bytes : List (Array UInt8)}
    (c : Crypto.Poly1305.X86_64.CodeAuthority bytes base a)
    (valid : (⟨base, Crypto.Keccak256.byteLength bytes⟩ : Region).Valid)
    (inside : (⟨base, Crypto.Keccak256.byteLength bytes⟩ : Region).Contains p) :
    canonical p = true ∧ a.executable p := by
  have index : (p - base).toNat < Crypto.Keccak256.byteLength bytes := by
    change base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + Crypto.Keccak256.byteLength bytes at inside
    rw [BitVec.toNat_sub]
    omega
  exact (address_reconstruct base p) ▸ c.code (p - base).toNat index

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem generator_invocation {base : Val} {entry s : Cpu} {order : Nat}
    (c : ScopedInvocation base entry order) {events : List Event}
    (done : LinkedReplay base c.authority entry events s) (args : GeneratorArgs entry s base) :
    ∃ ready : Crypto.Kzg.FrFromU64.X86_64.Invocation (fromU64Base base),
      ready.cpu = s ∧ ready.authority = c.authority := by
  let wide := Crypto.Kzg.FrFromU64.X86_64.wideStack s
  let own := Crypto.Kzg.FrFromU64.X86_64.ownedStack s
  let out := Crypto.Kzg.FrFromU64.X86_64.outputRegion s
  let code := Crypto.Kzg.FrFromU64.X86_64.codeRegion (fromU64Base base)
  let mul := Crypto.Kzg.FrFromU64.X86_64.multiplyCodeRegion (fromU64Base base)
  let radix := Crypto.Kzg.FrFromU64.X86_64.radixRegion (fromU64Base base)
  let pool := Crypto.Kzg.FrFromU64.X86_64.constantsRegion (fromU64Base base)
  let input := Crypto.Kzg.FrFromU64.X86_64.inputRegion s
  have poolPlace : pool = Crypto.Kzg.FrMul.X86_64.poolRegion (multiplyBase base) := by
    unfold pool Crypto.Kzg.FrFromU64.X86_64.constantsRegion
    rw [generator_multiply_base]
  have mulPlace : mul = Crypto.Kzg.FrMul.X86_64.codeRegion (multiplyBase base) := by
    unfold mul Crypto.Kzg.FrFromU64.X86_64.multiplyCodeRegion
    rw [generator_multiply_base]
  have codePlace : code = wrapperArea base .generator := rfl
  have poolListed : pool ∈ fixedRegions base entry := by rw [poolPlace]; simp [fixedRegions]
  have mulListed : mul ∈ fixedRegions base entry := by rw [mulPlace]; simp [fixedRegions]
  have codeListed : code ∈ fixedRegions base entry := by rw [codePlace]; simp [fixedRegions]
  have radixListed : radix ∈ fixedRegions base entry := by simp [radix, fixedRegions]
  have widePlace := generator_stack_slice args.stack
  have ownedPlace := generator_owned_slice args.stack
  have inputPlace : input = generatorLiteral base := by
    change (⟨s.regs.get .rdi, 8⟩ : Region) = _
    rw [args.input]
    rfl
  have inputListed : input ∈ fixedRegions base entry := by rw [inputPlace]; simp [fixedRegions]
  have orderPos : 0 < order := by
    obtain ⟨k, _, _, rfl⟩ := c.validOrder
    exact Nat.two_pow_pos k
  have destPlace : out = element (entry.regs.get .rsi) 0 := by
    change (⟨s.regs.get .rsi, 32⟩ : Region) = _
    rw [args.output]
    simp [element, outputRegion, regionSlice]
  have wideInside : ∀ p, wide.Contains p → (stackArea entry).Contains p := by
    rw [show wide = _ from widePlace]
    exact regionSlice_inside _ _ _ c.stackValid (by change 64 + 144 ≤ 328; decide)
  have destInside : ∀ p, out.Contains p → (tableArea entry order).Contains p := by
    rw [destPlace]
    exact fun _ h => element_contains c.tableValid orderPos h
  have generatorAligned := add_aligned_8 c.imageAlign
    (show (BitVec.ofInt 64 x86FromU64Delta).toNat % 8 = 0 by decide +kernel)
  have productAligned := add_aligned_8 c.imageAlign
    (show (BitVec.ofInt 64 x86MultiplyDelta).toNat % 8 = 0 by decide +kernel)
  have same_modulus (off : Nat) (fits : off + 8 ≤ 40) :
      constantWord s (multiplyBase base) off = constantWord entry (multiplyBase base) off := by
    have fixed := c.fixed_word done poolListed off (by rwa [poolPlace])
    simpa only [poolPlace, constantWord, Crypto.Kzg.FrMul.X86_64.poolRegion, BitVec.ofNat_add, BitVec.add_assoc]
      using fixed
  have modulusSame : correctionConstants s (multiplyBase base) = correctionConstants entry (multiplyBase base) := by
    simp only [correctionConstants, same_modulus 0 (by decide), same_modulus 8 (by decide), same_modulus 16 (by decide),
      same_modulus 24 (by decide)]
  refine ⟨{
    cpu := s
    authority := c.authority
    pc := args.pc
    live := args.live
    code := done.keeps_code (c.code .generator) (c.image .generator)
    multiplyImage := ?_
    stackAlign := by
      change (s.regs.get .rsp).toNat % 16 = 8
      rw [args.stack]
      exact child_stack_aligned c.toInvocation
    radixAlign := ?_
    inputAlign := by
      change input.base.toNat % 8 = 0
      rw [inputPlace]
      exact add_aligned_8 c.imageAlign (by decide +kernel)
    outputAlign := by
      change (s.regs.get .rsi).toNat % 8 = 0
      rw [args.output]
      exact c.tableAlign
    constantsAlign := ?_
    stackValid := by rw [widePlace]; exact regionSlice_valid _ _ _ c.stackValid (by change _ ≤ 328; decide)
    codeValid := c.fixedValid _ codeListed
    calleeValid := c.fixedValid _ mulListed
    inputValid := c.fixedValid _ inputListed
    radixValid := c.fixedValid _ radixListed
    outputValid := by
      change out.Valid
      rw [destPlace]
      exact element_valid c.tableValid orderPos
    constantsValid := c.fixedValid _ poolListed
    stackInput := disjoint_subsets (c.stackFixed _ inputListed) wideInside (fun _ h => h)
    outputInput := disjoint_subsets (c.tableFixed _ inputListed) destInside (fun _ h => h)
    stackRadix := disjoint_subsets (c.stackFixed _ radixListed) wideInside (fun _ h => h)
    stackOutput := disjoint_subsets c.stackTable wideInside destInside
    stackConstants := disjoint_subsets (c.stackFixed _ poolListed) wideInside (fun _ h => h)
    stackCode := disjoint_subsets (c.stackFixed _ codeListed) wideInside (fun _ h => h)
    stackCallee := disjoint_subsets (c.stackFixed _ mulListed) wideInside (fun _ h => h)
    outputCode := disjoint_subsets (c.tableFixed _ codeListed) destInside (fun _ h => h)
    outputCallee := disjoint_subsets (c.tableFixed _ mulListed) destInside (fun _ h => h)
    outputConstants := disjoint_subsets (c.tableFixed _ poolListed) destInside (fun _ h => h)
    codeRights := ?_
    calleeRights := ?_
    outputRadix := disjoint_subsets (c.tableFixed _ radixListed) destInside (fun _ h => h)
    readInput := c.fixed_read inputListed
    readRadix := c.fixed_read radixListed
    readConstants := c.fixed_read poolListed
    readStack := fun p hit => c.readable p (.inr (.inl (wideInside p hit)))
    writeStack := fun p hit => c.stack_write (off := 64) (len := 136)
      (by change 64 + 136 ≤ 328; decide) p (ownedPlace ▸ hit)
    writeOutput := fun p hit => c.writable p (.inr (destInside p hit))
    returnCanonical := by
      change canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
      rw [args.link]
      exact args.returnCanonical
    radixImage := ?_
    modulusImage := ?_
    inverseImage := ?_
  }, rfl, rfl⟩
  · rw [generator_multiply_base]
    exact done.keeps_code c.multiplyCode c.multiplyImage
  · exact add_aligned_8 generatorAligned (by decide +kernel)
  · change pool.base.toNat % 8 = 0
    rw [poolPlace]
    exact add_aligned_8 productAligned (by decide +kernel)
  · intro p hit
    have h := code_rights (c.code .generator) (c.fixedValid _ codeListed) hit
    exact h
  · intro p hit
    have codeValid : (Crypto.Kzg.FrMul.X86_64.codeRegion (multiplyBase base)).Valid := by
      rw [← mulPlace]
      exact c.fixedValid _ mulListed
    have codeHit : (Crypto.Kzg.FrMul.X86_64.codeRegion (multiplyBase base)).Contains p := by
      rw [← mulPlace]
      exact hit
    have h := code_rights c.multiplyCode codeValid codeHit
    exact h
  · rw [c.fixed_limbs done radixListed (by change 32 ≤ 32; decide)]
    exact c.radix
  · rw [generator_multiply_base, modulusSame]
    exact c.modulusBytes
  · rw [generator_multiply_base, same_modulus 32 (by decide)]
    exact c.inverse

end Crypto.Kzg.RootsOfUnity.Qualified.X86_64
