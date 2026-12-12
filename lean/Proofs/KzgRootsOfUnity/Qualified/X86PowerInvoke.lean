import Proofs.KzgRootsOfUnity.Qualified.X86Convert

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.RootsOfUnity.Qualified.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets frame_base_end)
open Crypto.Kzg.FrMul.X86_64 (constantWord correctionConstants)
open Crypto.P256.ModAdd.X86_64 (readLimbs)

structure PowerArgs (entry s : Cpu) (base : Val) : Prop where
  pc : s.rip = powerBase base
  live : s.ms = none
  stack : s.regs.get .rsp = childStack entry
  returnCanonical : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  input : s.regs.get .rdi = entry.regs.get .rsi
  expPtr : s.regs.get .rsi = locals entry
  output : s.regs.get .rdx = locals entry + 32#64
  value : (readLimbs s.mem (entry.regs.get .rsi)).value = FrInverse.encodeValue generator

theorem power_invocation {base : Val} {entry s : Cpu} {order : Nat}
    (c : ScopedInvocation base entry order) {events : List Event}
    (path : LinkedReplay base c.authority entry events s) (args : PowerArgs entry s base) :
    ∃ child : Crypto.Kzg.FrPow.X86_64.Invocation (powerBase base),
      child.cpu = s ∧ child.authority = c.authority := by
  let st := Crypto.Kzg.FrPow.X86_64.totalStack s
  let ret := Crypto.Kzg.FrPow.X86_64.linkedReturn s
  let input := Crypto.Kzg.FrPow.X86_64.inputArea s
  let out := Crypto.Kzg.FrPow.X86_64.outputArea s
  let exp := Crypto.Kzg.FrPow.X86_64.exponentInput s
  let one := Crypto.Kzg.FrPow.X86_64.linkedOne (powerBase base)
  let pool := Crypto.Kzg.FrMul.X86_64.poolRegion (multiplyBase base)
  have mulPlace : Crypto.Kzg.FrPow.X86_64.multiplyAddress (powerBase base) = multiplyBase base :=
    by
      change Crypto.Kzg.FrPow.X86_64.productBase (powerBase base) = _
      rw [Crypto.Kzg.FrPow.X86_64.productBase, powerBase, multiplyBase, BitVec.add_assoc]
      rfl
  have oneListed : one ∈ fixedRegions base entry := by simp [one, fixedRegions]
  have poolListed : pool ∈ fixedRegions base entry := by simp [pool, fixedRegions]
  have mulListed : Crypto.Kzg.FrMul.X86_64.codeRegion (multiplyBase base) ∈ fixedRegions base entry := by
    simp [fixedRegions]
  have codeListed : wrapperArea base .power ∈ fixedRegions base entry := by simp [fixedRegions]
  have retPlace : ret = regionSlice (stackArea entry) 200 8 := by
    change (⟨s.regs.get .rsp, 8⟩ : Region) = _
    rw [args.stack]
    exact linkage_slice entry
  have expPlace : exp = regionSlice (stackArea entry) 208 32 := by
    change (⟨s.regs.get .rsi, 32⟩ : Region) = _
    rw [args.expPtr]
    exact exponent_slice entry
  have outPlace : out = regionSlice (stackArea entry) 240 32 := by
    change (⟨s.regs.get .rdx, 32⟩ : Region) = _
    rw [args.output]
    exact point_slice entry
  have inPlace : input = element (entry.regs.get .rsi) 0 := by
    change (⟨s.regs.get .rdi, 32⟩ : Region) = _
    rw [args.input]
    simp [element, outputRegion, regionSlice]
  have orderPos : 0 < order := by
    obtain ⟨k, _, _, rfl⟩ := c.validOrder
    exact Nat.two_pow_pos k
  have stackPlace : st = regionSlice (stackArea entry) 0 200 := power_stack_slice args.stack
  have stackIn : ∀ p, st.Contains p → (stackArea entry).Contains p := by
    rw [stackPlace]
    exact regionSlice_inside _ _ _ c.stackValid (by change 0 + 200 ≤ 328; decide)
  have outIn : ∀ p, out.Contains p → (stackArea entry).Contains p := by
    rw [outPlace]
    exact regionSlice_inside _ _ _ c.stackValid (by change 240 + 32 ≤ 328; decide)
  have inTable : ∀ p, input.Contains p → (tableArea entry order).Contains p := by
    rw [inPlace]
    exact fun _ h => element_contains c.tableValid orderPos h
  have stable (off : Nat) (fits : off + 8 ≤ 40) :
      constantWord s (multiplyBase base) off = constantWord entry (multiplyBase base) off := by
    have same := c.fixed_word path poolListed off fits
    simpa only [pool, constantWord, Crypto.Kzg.FrMul.X86_64.poolRegion, BitVec.ofNat_add, BitVec.add_assoc] using same
  have stableCorrection : correctionConstants s (multiplyBase base) = correctionConstants entry (multiplyBase base) := by
    simp only [correctionConstants, stable 0 (by decide), stable 8 (by decide), stable 16 (by decide), stable 24 (by decide)]
  have separate (r : Region) (listed : r ∈ fixedRegions base entry) :
      st.Disjoint r ∧ out.Disjoint r :=
    ⟨disjoint_subsets (c.stackFixed r listed) stackIn (fun _ h => h),
     disjoint_subsets (c.stackFixed r listed) outIn (fun _ h => h)⟩
  have stInput := disjoint_subsets c.stackTable stackIn inTable
  have outInput := disjoint_subsets c.stackTable outIn inTable
  have stRet : st.Disjoint ret := by
    rw [stackPlace, retPlace]
    exact regionSlices_disjoint _ _ _ _ _ c.stackValid (by decide) (by change 200 + 8 ≤ 328; decide)
  have outRet : out.Disjoint ret := by
    rw [outPlace, retPlace]
    intro p hit
    exact regionSlices_disjoint _ 200 8 240 32 c.stackValid (by decide) (by change 240 + 32 ≤ 328; decide) p ⟨hit.2, hit.1⟩
  have stExp : st.Disjoint exp := by
    rw [stackPlace, expPlace]
    exact regionSlices_disjoint _ _ _ _ _ c.stackValid (by decide) (by change 208 + 32 ≤ 328; decide)
  have outExp : out.Disjoint exp := by
    rw [outPlace, expPlace]
    intro p hit
    exact regionSlices_disjoint _ 208 32 240 32 c.stackValid (by decide) (by change 240 + 32 ≤ 328; decide) p ⟨hit.2, hit.1⟩
  refine ⟨{
    cpu := s
    authority := c.authority
    pc := args.pc
    live := args.live
    code := ?_
    codeExtent := ?_
    codeAccess := ?_
    product := ?_
    productExtent := ?_
    productAccess := ?_
    stackAvailable := ?_
    stackAligned := by rw [args.stack]; exact child_stack_aligned c.toInvocation
    stackRead := fun p hit => c.readable p (.inr (.inl (stackIn p hit)))
    stackWrite := fun p hit => c.writable p (.inl (stackIn p hit))
    returnExtent := by change ret.Valid; rw [retPlace]; exact regionSlice_valid _ _ _ c.stackValid (by change 200 + 8 ≤ 328; decide)
    returnRead := fun p hit => c.stack_read (off := 200) (len := 8) (by change 200 + 8 ≤ 328; decide) p (retPlace ▸ hit)
    returnTarget := args.returnCanonical
    returnSeparate := stRet
    outputReturn := outRet
    inputExtent := by change input.Valid; rw [inPlace]; exact element_valid c.tableValid orderPos
    inputRead := fun p hit => c.readable p (.inr (.inr (inTable p hit)))
    outputExtent := by change out.Valid; rw [outPlace]; exact regionSlice_valid _ _ _ c.stackValid (by change 240 + 32 ≤ 328; decide)
    outputWrite := fun p hit => c.writable p (.inl (outIn p hit))
    stackInput := stInput
    stackOutput := ?_
    oneExtent := c.fixedValid _ oneListed
    oneRead := c.fixed_read oneListed
    oneMatch := (c.fixed_limbs path oneListed (by change 32 ≤ 32; decide)).trans c.powerOneBytes
    stackOne := (separate one oneListed).1
    expExtent := by change exp.Valid; rw [expPlace]; exact regionSlice_valid _ _ _ c.stackValid (by change 208 + 32 ≤ 328; decide)
    expRead := fun p hit => c.stack_read (off := 208) (len := 32) (by change 208 + 32 ≤ 328; decide) p (expPlace ▸ hit)
    stackExp := stExp
    poolExtent := by rw [mulPlace]; exact c.fixedValid _ poolListed
    poolRead := by rw [mulPlace]; exact c.fixed_read poolListed
    modulusMatches := by rw [mulPlace, stableCorrection]; exact c.modulusBytes
    inverseMatches := by rw [mulPlace, stable 32 (by decide)]; exact c.inverse
    stackPool := by rw [mulPlace]; exact (separate pool poolListed).1
    canonicalInput := by change (readLimbs s.mem (s.regs.get .rdi)).value < _; rw [args.input, args.value]; exact FrInverse.encoded_canonical generator
    partition := ?_
    }, rfl, rfl⟩
  · intro w
    cases w
    exact path.keeps_code (c.code .power) (c.image .power)
  · intro w
    cases w
    exact c.fixedValid _ codeListed
  · intro w i hit
    cases w
    exact (c.code .power).code i hit
  · rw [mulPlace]
    exact path.keeps_code c.multiplyCode c.multiplyImage
  · change (Crypto.Kzg.FrMul.X86_64.codeRegion (Crypto.Kzg.FrPow.X86_64.multiplyAddress (powerBase base))).Valid
    rw [mulPlace]
    exact c.fixedValid _ mulListed
  · intro i hit
    rw [mulPlace]
    exact c.multiplyCode.code i hit
  · rw [args.stack, child_stack]
    have free := c.stackSpace
    have room := frame_base_end (entry.regs.get .rsp) 128 (by omega)
    change (entry.regs.get .rsp - 128#64).toNat + 128 = (entry.regs.get .rsp).toNat at room
    omega
  · change st.Disjoint out
    rw [stackPlace, outPlace]
    exact regionSlices_disjoint _ _ _ _ _ c.stackValid (by decide) (by change 240 + 32 ≤ 328; decide)
  · intro p owned shared
    change st.Contains p ∨ out.Contains p at owned
    rcases shared with ⟨w, code⟩ | mul | link | oneHit | exponentHit | poolHit | inputHit
    · cases w
      exact owned.elim (fun h => (separate _ codeListed).1 p ⟨h, code⟩)
        (fun h => (separate _ codeListed).2 p ⟨h, code⟩)
    · change (Crypto.Kzg.FrMul.X86_64.codeRegion (Crypto.Kzg.FrPow.X86_64.multiplyAddress (powerBase base))).Contains p at mul
      rw [mulPlace] at mul
      exact owned.elim (fun h => (separate _ mulListed).1 p ⟨h, mul⟩)
        (fun h => (separate _ mulListed).2 p ⟨h, mul⟩)
    · exact owned.elim (fun h => stRet p ⟨h, link⟩) (fun h => outRet p ⟨h, link⟩)
    · exact owned.elim (fun h => (separate one oneListed).1 p ⟨h, oneHit⟩)
        (fun h => (separate one oneListed).2 p ⟨h, oneHit⟩)
    · exact owned.elim (fun h => stExp p ⟨h, exponentHit⟩) (fun h => outExp p ⟨h, exponentHit⟩)
    · rw [mulPlace] at poolHit
      exact owned.elim (fun h => (separate pool poolListed).1 p ⟨h, poolHit⟩)
        (fun h => (separate pool poolListed).2 p ⟨h, poolHit⟩)
    · exact owned.elim (fun h => stInput p ⟨h, inputHit⟩) (fun h => outInput p ⟨h, inputHit⟩)

end Crypto.Kzg.RootsOfUnity.Qualified.X86_64
