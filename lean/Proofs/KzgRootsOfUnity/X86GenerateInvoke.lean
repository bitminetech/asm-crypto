import Proofs.KzgRootsOfUnity.X86Resources

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.ARM64.Imported (caller_region_contains_offset address_reconstruct)
open Crypto.Kzg.FrMul.X86_64 (constantWord correctionConstants)
open Crypto.Kzg.FrMul (pack negInverse)
open Crypto.P256.ModAdd.X86_64 (readLimbs)

structure GeneratorArgs (entry s : Cpu) (base : Val) : Prop where
  pc : s.rip = fromU64Base base
  live : s.ms = none
  stack : s.regs.get .rsp = childStack entry
  output : s.regs.get .rdi = locals entry + 32#64
  seven : s.regs.get .rsi = 7#64
  link : s.mem.readSize .q (s.regs.get .rsp) = base + 0x65#64
  returnCanonical : canonical (base + 0x65#64) = true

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

private theorem frame_split {p : Val} (r : Region) (valid : r.Valid) (inside : (regionSlice r 32 144).Contains p)
    (fits : 176 ≤ r.bytes) : (regionSlice r 32 136).Contains p ∨ (regionSlice r 168 8).Contains p := by
  unfold Region.Valid at valid
  unfold Region.Contains regionSlice at inside ⊢
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 32 < 2 ^ 64 by decide),
    Nat.mod_eq_of_lt (show 168 < 2 ^ 64 by decide),
    Nat.mod_eq_of_lt (show r.base.toNat + 32 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show r.base.toNat + 168 < 2 ^ 64 by omega)] at inside ⊢
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem generator_invocation {base : Val} {entry s : Cpu} {order : Nat}
    (c : Invocation base entry order) {events : List Event}
    (done : LinkedReplay base c.authority entry events s) (args : GeneratorArgs entry s base) :
    ∃ ready : Crypto.Kzg.FrFromU64.X86_64.Invocation (fromU64Base base),
      ready.cpu = s ∧ ready.authority = restrict c.authority (Crypto.Kzg.FrFromU64.X86_64.scope (fromU64Base base) s) := by
  let wide := Crypto.Kzg.FrFromU64.X86_64.wideStack s
  let own := Crypto.Kzg.FrFromU64.X86_64.ownedStack s
  let out := Crypto.Kzg.FrFromU64.X86_64.outputRegion s
  let code := Crypto.Kzg.FrFromU64.X86_64.codeRegion (fromU64Base base)
  let mul := Crypto.Kzg.FrFromU64.X86_64.multiplyCodeRegion (fromU64Base base)
  let radix := Crypto.Kzg.FrFromU64.X86_64.radixRegion (fromU64Base base)
  let pool := Crypto.Kzg.FrFromU64.X86_64.constantsRegion (fromU64Base base)
  let scope := Crypto.Kzg.FrFromU64.X86_64.scope (fromU64Base base) s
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
  have destPlace : out = regionSlice (stackArea entry) 208 32 := by
    change (⟨s.regs.get .rdi, 32⟩ : Region) = _
    rw [args.output, point_slice]
  have linkPlace : Crypto.Kzg.FrFromU64.X86_64.linkageRegion s = regionSlice (stackArea entry) 168 8 := by
    change (⟨s.regs.get .rsp, 8⟩ : Region) = _
    rw [args.stack, linkage_slice]
  have wideInside : ∀ p, wide.Contains p → (stackArea entry).Contains p := by
    rw [show wide = _ from widePlace]
    exact regionSlice_inside _ _ _ c.stackValid (by change _ ≤ 296; decide)
  have destInside : ∀ p, out.Contains p → (stackArea entry).Contains p := by
    rw [destPlace]
    exact regionSlice_inside _ _ _ c.stackValid (by change _ ≤ 296; decide)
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
  let access := restrict c.authority scope
  refine ⟨{
    cpu := s
    authority := access
    pc := args.pc
    live := args.live
    code := done.keeps_code (c.code .generator) (c.image .generator)
    multiplyImage := ?_
    stackAlign := by
      change (s.regs.get .rsp).toNat % 16 = 8
      rw [args.stack]
      exact child_stack_aligned c
    radixAlign := ?_
    outputAlign := by
      change (s.regs.get .rdi).toNat % 8 = 0
      rw [args.output]
      exact point_aligned c
    constantsAlign := ?_
    stackValid := by rw [widePlace]; exact regionSlice_valid _ _ _ c.stackValid (by change _ ≤ 296; decide)
    codeValid := c.fixedValid _ codeListed
    calleeValid := c.fixedValid _ mulListed
    radixValid := c.fixedValid _ radixListed
    outputValid := by
      change out.Valid
      rw [destPlace]
      exact regionSlice_valid _ _ _ c.stackValid (by change 208 + 32 ≤ 296; decide)
    constantsValid := c.fixedValid _ poolListed
    stackRadix := disjoint_subsets (c.stackFixed _ radixListed) wideInside (fun _ h => h)
    stackOutput := by
      change wide.Disjoint out
      rw [show wide = _ from widePlace, destPlace]
      exact regionSlices_disjoint _ _ _ _ _ c.stackValid (by decide) (by change _ ≤ 296; decide)
    stackConstants := disjoint_subsets (c.stackFixed _ poolListed) wideInside (fun _ h => h)
    stackCode := disjoint_subsets (c.stackFixed _ codeListed) wideInside (fun _ h => h)
    stackCallee := disjoint_subsets (c.stackFixed _ mulListed) wideInside (fun _ h => h)
    outputCode := disjoint_subsets (c.stackFixed _ codeListed) destInside (fun _ h => h)
    outputCallee := disjoint_subsets (c.stackFixed _ mulListed) destInside (fun _ h => h)
    outputConstants := disjoint_subsets (c.stackFixed _ poolListed) destInside (fun _ h => h)
    codeRights := ?_
    calleeRights := ?_
    codeReadOnly := fun p h w => (c.code .generator).separate p h.1 w.1
    outputRadix := disjoint_subsets (c.stackFixed _ radixListed) destInside (fun _ h => h)
    readRadix := ?_
    readConstants := ?_
    readStack := ?_
    writeStack := ?_
    writeOutput := ?_
    returnCanonical := by
      change canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
      rw [args.link]
      exact args.returnCanonical
    radixImage := ?_
    modulusImage := ?_
    inverseImage := ?_
    permissions := restrict_scoped _ _
  }, rfl, rfl⟩
  · rw [generator_multiply_base]
    exact done.keeps_code c.multiplyCode c.multiplyImage
  · exact add_aligned_8 generatorAligned (by decide +kernel)
  · change pool.base.toNat % 8 = 0
    rw [poolPlace]
    exact add_aligned_8 productAligned (by decide +kernel)
  · intro p hit
    have h := code_rights (c.code .generator) (c.fixedValid _ codeListed) hit
    exact ⟨h.1, h.2, .inl (.inl hit)⟩
  · intro p hit
    have codeValid : (Crypto.Kzg.FrMul.X86_64.codeRegion (multiplyBase base)).Valid := by
      rw [← mulPlace]
      exact c.fixedValid _ mulListed
    have codeHit : (Crypto.Kzg.FrMul.X86_64.codeRegion (multiplyBase base)).Contains p := by
      rw [← mulPlace]
      exact hit
    have h := code_rights c.multiplyCode codeValid codeHit
    exact ⟨h.1, h.2, .inl (.inr (.inl hit))⟩
  · intro p hit
    have h := c.fixed_read radixListed p hit
    exact ⟨h.1, h.2, .inl (.inr (.inr (.inr (.inr hit))))⟩
  · intro p hit
    have h := c.fixed_read poolListed p hit
    exact ⟨h.1, h.2, .inl (.inr (.inr (.inl hit)))⟩
  · intro p hit
    have h := c.readable p (.inr (.inl (wideInside p hit)))
    have readableScope : scope.protected p := by
      rw [widePlace] at hit
      have joined := frame_split (stackArea entry) c.stackValid hit (by change 176 ≤ 296; decide)
      rcases joined with inside | inside
      · exact .inr (.inl (ownedPlace.symm ▸ inside))
      · exact .inl (.inr (.inr (.inr (.inl (linkPlace.symm ▸ inside)))))
    exact ⟨h.1, h.2, readableScope⟩
  · intro p hit
    have h := c.stack_write (off := 32) (len := 136) (by change 32 + 136 ≤ 296; decide) p (ownedPlace ▸ hit)
    exact ⟨h.1, h.2, .inl hit⟩
  · intro p hit
    have h := c.writable p (.inl (destInside p hit))
    exact ⟨h.1, h.2, .inr hit⟩
  · rw [c.fixed_limbs done radixListed (by change 32 ≤ 32; decide)]
    exact c.radix
  · rw [generator_multiply_base, modulusSame]
    exact c.modulusBytes
  · rw [generator_multiply_base, same_modulus 32 (by decide)]
    exact c.inverse

end Crypto.Kzg.RootsOfUnity.X86_64
