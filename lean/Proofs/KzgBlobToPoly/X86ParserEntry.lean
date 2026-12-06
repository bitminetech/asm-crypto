import Proofs.KzgBlobToPoly.X86Invocation

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlice_subset disjoint_subsets
  stackRegion_slice)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Kzg.FrFromDigest.X86_64 (stack wideStack)
open Crypto.Kzg.FrFromBytes.X86_64 (ownedStack linkageRegion)

structure AtParser {base : Val} (c : Invocation base) (s : Cpu) (i : Nat) : Prop where
  pc : s.rip = parserBase base
  live : s.ms = none
  stack : s.regs.get .rsp = c.cpu.regs.get .rsp - 64#64
  output : s.regs.get .rdi = (valueArea (c.cpu.regs.get .rdi) c.n i).base
  input : s.regs.get .rsi = (valueArea (c.cpu.regs.get .rsi) c.n i).base
  link : s.mem.readSize .q (s.regs.get .rsp) = base + 50#64

structure ParserResources {base : Val} (c : Invocation base) (s : Cpu) : Prop where
  loaded : ∀ r : Image, loaded r.bytes (r.address base) s
  radix : (Crypto.P256.ModAdd.X86_64.readLimbs s.mem (Child.radixRegion (parserBase base)).base).value =
    Crypto.Kzg.FrFromDigest.radixSquared
  modulus : Crypto.Kzg.FrMul.pack (Crypto.Kzg.FrMul.X86_64.correctionConstants s (Child.multiplyBase (parserBase base))) =
    Crypto.Kzg.FrSub.modulus
  inverse : Crypto.Kzg.FrMul.X86_64.constantWord s (Child.multiplyBase (parserBase base)) 32 =
    BitVec.ofNat 64 Crypto.Kzg.FrMul.negInverse

theorem Invocation.resources {base : Val} (c : Invocation base) : ParserResources c c.cpu :=
  ⟨c.image, c.radixImage, c.modulusImage, c.inverseImage⟩

theorem canonical_site {base : Val} (c : Invocation base) (r : Image) (j : Nat)
    (fits : j < byteLength r.bytes) : canonical (r.address base + BitVec.ofNat 64 j) = true :=
  ((c.code r).code j fits).1

private theorem contains_code {r : Region} {p : Val} (valid : r.Valid) (held : r.Contains p) :
    ∃ j < r.bytes, p = r.base + BitVec.ofNat 64 j := by
  let j := p.toNat - r.base.toNat
  have limits := held
  change r.base.toNat ≤ p.toNat ∧ p.toNat < r.base.toNat + r.bytes at limits
  refine ⟨j, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := p.isLt; omega : j < 2^64)]
  have sum : r.base.toNat + j = p.toNat := by omega
  rw [sum, Nat.mod_eq_of_lt p.isLt]

theorem split_stack {base : Val} {c : Invocation base} {s : Cpu} {i : Nat} (point : AtParser c s i) :
    wideStack s = regionSlice (stackArea c.cpu) 0 144 ∧ ownedStack s = regionSlice (stackArea c.cpu) 0 136 ∧
      linkageRegion s = regionSlice (stackArea c.cpu) 136 8 := by
  change (⟨s.regs.get .rsp - 136#64, 144⟩ : Region) = ⟨c.cpu.regs.get .rsp - 200#64 + 0#64, 144⟩ ∧
    (⟨s.regs.get .rsp - 136#64, 136⟩ : Region) = ⟨c.cpu.regs.get .rsp - 200#64 + 0#64, 136⟩ ∧
    (⟨s.regs.get .rsp, 8⟩ : Region) = ⟨c.cpu.regs.get .rsp - 200#64 + 136#64, 8⟩
  rw [point.stack, BitVec.sub_sub, BitVec.add_zero]
  have adjust : c.cpu.regs.get .rsp - 200#64 + 136#64 = c.cpu.regs.get .rsp - 64#64 := by
    rw [show (200#64 : Val) = 64#64 + 136#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  exact ⟨rfl, rfl, congrArg (fun p => (⟨p, 8⟩ : Region)) adjust.symm⟩

private theorem stack_coverage {base : Val} {c : Invocation base} {s : Cpu} {i : Nat}
    (point : AtParser c s i) (p : Val) (held : (wideStack s).Contains p) :
    (linkageRegion s).Contains p ∨ (ownedStack s).Contains p := by
  obtain ⟨whole, own, link⟩ := split_stack point
  rw [whole] at held
  rw [link, own]
  let area := stackArea c.cpu
  have tail : (regionSlice area 136 8).base.toNat = area.base.toNat + 136 := by
    change (area.base + 136#64).toNat = _
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (by
      have valid := c.stack_valid
      change area.base.toNat + 200 ≤ 2^64 at valid
      change area.base.toNat + 136 < 2^64
      omega)
  change (area.base + 0#64).toNat ≤ p.toNat ∧
    p.toNat < (area.base + 0#64).toNat + 144 at held
  change ((regionSlice area 136 8).base.toNat ≤ p.toNat ∧ p.toNat < (regionSlice area 136 8).base.toNat + 8) ∨
    ((area.base + 0#64).toNat ≤ p.toNat ∧ p.toNat < (area.base + 0#64).toNat + 136)
  rw [tail]
  simp only [BitVec.add_zero] at held ⊢
  omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
def parser_passing {base : Val} {c : Invocation base} {s : Cpu} {i : Nat}
    (point : AtParser c s i) (index : i < c.n) (res : ParserResources c s) :
    Parser.Passing (parserBase base) s c.authority := by
  have text : Child.codeRegion (parserBase base) ∈ fixedRegions base c.cpu := by simp [fixedRegions]
  have mul : Child.multiplyCodeRegion (parserBase base) ∈ fixedRegions base c.cpu := by simp [fixedRegions]
  have consts : Child.constantsRegion (parserBase base) ∈ fixedRegions base c.cpu := by simp [fixedRegions]
  have radix : Child.radixRegion (parserBase base) ∈ fixedRegions base c.cpu := by simp [fixedRegions]
  obtain ⟨frame, own, link⟩ := split_stack point
  have childOut : Crypto.Kzg.FrFromBytes.X86_64.outputRegion s =
      valueArea (c.cpu.regs.get .rdi) c.n i := by
    unfold Crypto.Kzg.FrFromBytes.X86_64.outputRegion
    rw [point.output]
    rfl
  have childIn : Crypto.Kzg.FrFromBytes.X86_64.inputRegion s =
      valueArea (c.cpu.regs.get .rsi) c.n i := by
    unfold Crypto.Kzg.FrFromBytes.X86_64.inputRegion
    rw [point.input]
    rfl
  have frameIn := fun p (held : (wideStack s).Contains p) =>
    regionSlice_inside (stackArea c.cpu) 0 144 c.stack_valid (by change 0 + 144 ≤ 200; decide) p (frame ▸ held)
  have ownIn := fun p (held : (ownedStack s).Contains p) =>
    regionSlice_inside (stackArea c.cpu) 0 136 c.stack_valid (by change 0 + 136 ≤ 200; decide) p (own ▸ held)
  have outIn := fun p (held : (Crypto.Kzg.FrFromBytes.X86_64.outputRegion s).Contains p) =>
    value_inside c.outputValid index p (childOut ▸ held)
  have inputIn := fun p (held : (Crypto.Kzg.FrFromBytes.X86_64.inputRegion s).Contains p) =>
    value_inside c.inputValid index p (childIn ▸ held)
  have fixedRead {r : Region} (tag : r ∈ fixedRegions base c.cpu) (p : Val) (held : r.Contains p) :=
    c.readable p (.inl (.inr ⟨r, tag, held⟩))
  have frameSep {r : Region} (tag : r ∈ fixedRegions base c.cpu) : (wideStack s).Disjoint r :=
    fun p both => c.stackFixed r tag p ⟨frameIn p both.1, both.2⟩
  have outSep {r : Region} (tag : r ∈ fixedRegions base c.cpu) :
      (Crypto.Kzg.FrFromBytes.X86_64.outputRegion s).Disjoint r :=
    fun p both => c.outputFixed r tag p ⟨outIn p both.1, both.2⟩
  refine {
    pc := point.pc
    live := point.live
    code := res.loaded (.child .wrapper)
    multiplyImage := res.loaded (.child .callee)
    stackAlign := ?_
    radixAlign := c.radixAlign
    outputAlign := childOut.symm ▸ value_aligned _ _ _ c.outputAlign
    constantsAlign := c.poolAlign
    stackValid := frame.symm ▸ regionSlice_valid _ _ _ c.stack_valid (by change 0 + 144 ≤ 200; decide)
    codeValid := c.fixedValid _ text
    calleeValid := c.fixedValid _ mul
    inputValid := childIn.symm ▸ value_valid c.inputValid index
    radixValid := c.fixedValid _ radix
    outputValid := childOut.symm ▸ value_valid c.outputValid index
    constantsValid := c.fixedValid _ consts
    stackInput := fun p both => c.stackInput p ⟨frameIn p both.1, inputIn p both.2⟩
    outputInput := fun p both => c.outputInput p ⟨outIn p both.1, inputIn p both.2⟩
    stackRadix := frameSep radix
    stackOutput := fun p both => c.stackOutput p ⟨frameIn p both.1, outIn p both.2⟩
    stackConstants := frameSep consts
    stackCode := frameSep text
    stackCallee := frameSep mul
    outputCode := outSep text
    outputCallee := outSep mul
    outputConstants := outSep consts
    outputRadix := outSep radix
    codeRights := ?_
    calleeRights := ?_
    codeReadOnly := (c.code .wrapper).separate
    readInput := fun p held => c.readable p (.inl (.inl (inputIn p held)))
    readRadix := fixedRead radix
    readConstants := fixedRead consts
    readStack := fun p held => c.readable p (.inr (.inl (frameIn p held)))
    writeStack := fun p held => c.writable p (.inl (ownIn p held))
    writeOutput := fun p held => c.writable p (.inr (outIn p held))
    returnCanonical := ?_
    radixImage := res.radix
    modulusImage := res.modulus
    inverseImage := res.inverse
    stackCoverage := ?_
  }
  · unfold stack
    have room := c.stackRoom
    have size := (c.cpu.regs.get .rsp).isLt
    have sub : (c.cpu.regs.get .rsp - 64#64).toNat = (c.cpu.regs.get .rsp).toNat - 64 := by
      rw [BitVec.toNat_sub]
      change ((2^64 - 64) + (c.cpu.regs.get .rsp).toNat) % 2^64 = _
      omega
    rw [point.stack, sub]
    have initial := c.stackAlign
    omega
  · intro p held
    obtain ⟨off, fits, eq⟩ := contains_code (c.fixedValid _ text) held
    rw [eq]
    exact (c.code (.child .wrapper)).code off fits
  · intro p held
    obtain ⟨off, fits, eq⟩ := contains_code (c.fixedValid _ mul) held
    rw [eq]
    exact (c.code (.child .callee)).code off fits
  · unfold stack
    rw [point.link]
    exact canonical_site c .wrapper 50 (by decide +kernel)
  · intro p held
    rcases stack_coverage point p held with link | writable
    · exact .inl (.inr (.inr (.inr (.inl link))))
    · exact .inr (.inl writable)

end Crypto.Kzg.BlobToPoly.X86_64
