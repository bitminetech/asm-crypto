import Proofs.KzgRootsOfUnity.X86Setup

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets frame_base_end)
open Crypto.Kzg.FrPow (ExponentWords)
open Crypto.Kzg.FrInverse (encodeValue encoded_canonical)
open Crypto.Kzg.FrMul.X86_64 (constantWord correctionConstants)
open Crypto.P256.ModAdd.X86_64 (readLimbs)

structure PowerArgs (s t : Cpu) (base : Val) (order : Nat) : Prop where
  pc : t.rip = powerBase base
  live : t.ms = none
  stack : t.regs.get .rsp = childStack s
  ret : canonical (t.mem.readSize .q (t.regs.get .rsp)) = true
  dest : t.regs.get .rdi = locals s + 32#64
  input : t.regs.get .rsi = locals s + 32#64
  expPtr : t.regs.get .rdx = locals s
  value : (readLimbs t.mem (locals s + 32#64)).value = encodeValue generator
  words : ∀ i : Fin 4, t.mem.readSize .q (locals s + BitVec.ofNat 64 (8 * i.val)) =
    (ExponentWords.ofNat (exponent order)).word i.val

private def rootWrapper : Crypto.Kzg.FrInverse.X86_64.Wrapper → Wrapper
  | .inverse => .inverse
  | .power => .power

private theorem wrapper_address (base : Val) (w : Crypto.Kzg.FrInverse.X86_64.Wrapper) :
    w.address (powerAnchor base) = (rootWrapper w).address base := by
  cases w
  · rfl
  · exact power_placed base

private theorem wrapper_area (base : Val) (w : Crypto.Kzg.FrInverse.X86_64.Wrapper) :
    Crypto.Kzg.FrInverse.X86_64.codeArea w (powerAnchor base) = wrapperArea base (rootWrapper w) := by
  unfold Crypto.Kzg.FrInverse.X86_64.codeArea wrapperArea
  rw [wrapper_address]
  cases w <;> rfl

private theorem wrapper_fixed (base : Val) (s : Cpu) (w : Crypto.Kzg.FrInverse.X86_64.Wrapper) :
    wrapperArea base (rootWrapper w) ∈ fixedRegions base s := by
  cases w <;> simp [fixedRegions, rootWrapper]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2900000 in
theorem power_invocation {base : Val} {s t : Cpu} {order : Nat} (c : Invocation base s order)
    {events : List Event} (walk : LinkedReplay base c.authority s events t) (args : PowerArgs s t base order) :
    ∃ p : Crypto.Kzg.FrPow.X86_64.Invocation (powerAnchor base), p.cpu = t ∧
      p.authority = restrict c.authority (Crypto.Kzg.FrPow.X86_64.scope (powerAnchor base) t) := by
  let child := Crypto.Kzg.FrPow.X86_64.scope (powerAnchor base) t
  let a := restrict c.authority child
  let localStack := Crypto.Kzg.FrPow.X86_64.totalStack t
  let link := Crypto.Kzg.FrInverse.X86_64.linkedReturn t
  let input := Crypto.Kzg.FrInverse.X86_64.inputArea t
  let out := Crypto.Kzg.FrInverse.X86_64.outputArea t
  let exp := Crypto.Kzg.FrPow.X86_64.exponentArea t
  let one := Crypto.Kzg.FrInverse.X86_64.linkedOne (powerAnchor base)
  let pool := Crypto.Kzg.FrMul.X86_64.poolRegion (Crypto.Kzg.FrInverse.X86_64.productBase (powerAnchor base))
  have mul := multiply_placed base
  have mulAddr : Crypto.Kzg.FrInverse.X86_64.multiplyAddress (powerAnchor base) = multiplyBase base := mul
  have poolPlace : pool = Crypto.Kzg.FrMul.X86_64.poolRegion (multiplyBase base) := by unfold pool; rw [mul]
  have poolListed : pool ∈ fixedRegions base s := by rw [poolPlace]; simp [fixedRegions]
  have oneListed : one ∈ fixedRegions base s := by simp [one, fixedRegions]
  have muListed : Crypto.Kzg.FrMul.X86_64.codeRegion (multiplyBase base) ∈ fixedRegions base s := by simp [fixedRegions]
  have stackPlace : localStack = regionSlice (stackArea s) 0 168 := power_stack_slice args.stack
  have linkPlace : link = regionSlice (stackArea s) 168 8 := by
    change (⟨t.regs.get .rsp, 8⟩ : Region) = _
    rw [args.stack]
    exact linkage_slice s
  have inputPlace : input = regionSlice (stackArea s) 208 32 := by
    change (⟨t.regs.get .rsi, 32⟩ : Region) = _
    rw [args.input]
    exact point_slice s
  have expPlace : exp = regionSlice (stackArea s) 176 32 := by
    change (⟨t.regs.get .rdx, 32⟩ : Region) = _
    rw [args.expPtr]
    exact exponent_slice s
  have equalOutput : out = input := by
    change (⟨t.regs.get .rdi, 32⟩ : Region) = ⟨t.regs.get .rsi, 32⟩
    rw [args.dest, args.input]
  have stackIn : ∀ p, localStack.Contains p → (stackArea s).Contains p := by
    rw [stackPlace]
    exact regionSlice_inside _ _ _ c.stackValid (by change 0 + 168 ≤ 296; decide)
  have inputValid : input.Valid := by
    rw [inputPlace]
    exact regionSlice_valid _ _ _ c.stackValid (by change 208 + 32 ≤ 296; decide)
  have shape : localStack.Disjoint input := by
    rw [stackPlace, inputPlace]
    exact regionSlices_disjoint _ _ _ _ _ c.stackValid (by decide) (by change 208 + 32 ≤ 296; decide)
  have room : 168 ≤ (t.regs.get .rsp).toNat := by
    rw [args.stack, child_stack]
    have free := c.stackSpace
    have size := frame_base_end (s.regs.get .rsp) 128 (by omega)
    change (s.regs.get .rsp - 128#64).toNat + 128 = (s.regs.get .rsp).toNat at size
    omega
  have constWord (off : Nat) (fits : off + 8 ≤ 40) :
      constantWord t (multiplyBase base) off = constantWord s (multiplyBase base) off := by
    have same := c.fixed_word walk poolListed off (by rwa [poolPlace])
    simpa only [poolPlace, constantWord, Crypto.Kzg.FrMul.X86_64.poolRegion, BitVec.ofNat_add,
      BitVec.add_assoc] using same
  have constWords : correctionConstants t (multiplyBase base) = correctionConstants s (multiplyBase base) := by
    simp only [correctionConstants, constWord 0 (by decide), constWord 8 (by decide),
      constWord 16 (by decide), constWord 24 (by decide)]
  refine ⟨{
    cpu := t, authority := a
    pc := args.pc.trans (power_placed base).symm
    live := args.live
    code := ?_
    codeExtent := fun w => (wrapper_area base w).symm ▸ c.fixedValid _ (wrapper_fixed base s w)
    codeAccess := ?_
    product := ?_
    productExtent := ?_
    productAccess := ?_
    stackAvailable := room
    stackAligned := by rw [args.stack]; exact child_stack_aligned c
    stackRead := ?_
    stackWrite := ?_
    returnExtent := ?_
    returnRead := ?_
    returnTarget := args.ret
    returnSeparate := ?_
    outputReturn := ?_
    inputExtent := inputValid
    inputRead := ?_
    outputExtent := by change out.Valid; rw [equalOutput]; exact inputValid
    outputWrite := ?_
    stackInput := shape
    stackOutput := by change localStack.Disjoint out; rw [equalOutput]; exact shape
    oneExtent := c.fixedValid _ oneListed
    oneRead := ?_
    oneMatch := ?_
    stackOne := disjoint_subsets (c.stackFixed _ oneListed) stackIn (fun _ h => h)
    expExtent := ?_
    expRead := ?_
    stackExp := ?_
    poolExtent := c.fixedValid _ poolListed
    poolRead := ?_
    modulusMatches := ?_
    inverseMatches := ?_
    stackPool := disjoint_subsets (c.stackFixed _ poolListed) stackIn (fun _ h => h)
    canonicalInput := ?_
    permissions := restrict_scoped _ _
  }, rfl, rfl⟩
  · intro w
    rw [wrapper_address]
    cases w
    · exact walk.keeps_code (c.code .inverse) (c.image .inverse)
    · exact walk.keeps_code (c.code .power) (c.image .power)
  · intro w
    refine ⟨?_, fun p h write => (c.code (rootWrapper w)).separate p h.1 write.1⟩
    intro i within
    have grant := (c.code (rootWrapper w)).code i (by cases w <;> exact within)
    rw [← wrapper_address] at grant
    refine ⟨grant.1, grant.2, .inl (.inl ⟨w, ?_⟩)⟩
    exact caller_region_contains_offset _ ((wrapper_area base w).symm ▸ c.fixedValid _ (wrapper_fixed base s w)) i within
  · rw [mulAddr]
    exact walk.keeps_code c.multiplyCode c.multiplyImage
  · change (Crypto.Kzg.FrMul.X86_64.codeRegion (Crypto.Kzg.FrInverse.X86_64.productBase (powerAnchor base))).Valid
    rw [mul]
    exact c.fixedValid _ muListed
  · refine ⟨?_, fun p h write => c.multiplyCode.separate p h.1 write.1⟩
    intro i within
    rw [mulAddr]
    have h := c.multiplyCode.code i within
    refine ⟨h.1, h.2, .inl (.inr (.inl ?_))⟩
    change (Crypto.Kzg.FrMul.X86_64.codeRegion (Crypto.Kzg.FrInverse.X86_64.productBase (powerAnchor base))).Contains _
    rw [mul]
    exact caller_region_contains_offset _ (c.fixedValid _ muListed) i within
  · intro p hit
    have h := c.readable p (.inr (.inl (stackIn p hit)))
    exact ⟨h.1, h.2, .inr (.inl hit)⟩
  · intro p hit
    have h := c.writable p (.inl (stackIn p hit))
    exact ⟨h.1, h.2, .inl hit⟩
  · change link.Valid
    rw [linkPlace]
    exact regionSlice_valid _ _ _ c.stackValid (by change 168 + 8 ≤ 296; decide)
  · intro p hit
    have h := c.stack_read (off := 168) (len := 8) (by change 168 + 8 ≤ 296; decide) p (linkPlace ▸ hit)
    exact ⟨h.1, h.2, .inl (.inr (.inr (.inl hit)))⟩
  · change localStack.Disjoint link
    rw [stackPlace, linkPlace]
    exact regionSlices_disjoint _ _ _ _ _ c.stackValid (by decide) (by change 168 + 8 ≤ 296; decide)
  · change out.Disjoint link
    rw [equalOutput, inputPlace, linkPlace]
    intro p hit
    exact regionSlices_disjoint _ 168 8 208 32 c.stackValid (by decide)
      (by change 208 + 32 ≤ 296; decide) p ⟨hit.2, hit.1⟩
  · intro p hit
    have h := c.stack_read (off := 208) (len := 32) (by change 208 + 32 ≤ 296; decide) p (inputPlace ▸ hit)
    have target : out.Contains p := by rw [equalOutput]; exact hit
    exact ⟨h.1, h.2, .inr (.inr target)⟩
  · intro p hit
    have member : (regionSlice (stackArea s) 208 32).Contains p := by
      rwa [← inputPlace, ← equalOutput]
    have h := c.stack_write (by change 208 + 32 ≤ 296; decide) p member
    exact ⟨h.1, h.2, .inr hit⟩
  · intro p hit
    have h := c.fixed_read oneListed p hit
    exact ⟨h.1, h.2, .inl (.inr (.inr (.inr (.inl hit))))⟩
  · change readLimbs t.mem one.base = _
    rw [c.fixed_limbs walk oneListed (by change 32 ≤ 32; decide)]
    exact c.powerOneBytes
  · change exp.Valid
    rw [expPlace]
    exact regionSlice_valid _ _ _ c.stackValid (by change 176 + 32 ≤ 296; decide)
  · intro p hit
    have h := c.stack_read (off := 176) (len := 32) (by change 176 + 32 ≤ 296; decide) p (expPlace ▸ hit)
    have slot : (regionSlice (stackArea s) 176 32).Contains p := by rw [← expPlace]; exact hit
    have noOut : ¬out.Contains p := by
      rw [equalOutput, inputPlace]
      exact fun found => regionSlices_disjoint _ _ _ _ _ c.stackValid (by change 176 + 32 ≤ 208; decide)
        (by change 208 + 32 ≤ 296; decide) p ⟨slot, found⟩
    exact ⟨h.1, h.2, .inl (.inr (.inr (.inr (.inr (.inl ⟨hit, noOut⟩)))))⟩
  · change localStack.Disjoint exp
    rw [stackPlace, expPlace]
    exact regionSlices_disjoint _ _ _ _ _ c.stackValid (by decide) (by change 176 + 32 ≤ 296; decide)
  · intro p hit
    have h := c.fixed_read poolListed p hit
    exact ⟨h.1, h.2, .inl (.inr (.inr (.inr (.inr (.inr (.inl hit))))))⟩
  · rw [mulAddr, constWords]
    exact c.modulusBytes
  · rw [mulAddr, constWord 32 (by decide)]
    exact c.inverse
  · change (readLimbs t.mem (t.regs.get .rsi)).value < _
    rw [args.input, args.value]
    exact encoded_canonical generator

end Crypto.Kzg.RootsOfUnity.X86_64
