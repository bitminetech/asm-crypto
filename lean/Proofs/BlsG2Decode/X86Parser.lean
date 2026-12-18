import Proofs.BlsG2Decode.X86Scope

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG2Decode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView platformState)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG2InSubgroup.X86_64 (Included)
open Crypto.BlsG2Uncompress.X86_64 (callerInput callerLink linkedCode linkedLiteral callerScope)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

open Crypto.BlsG2Uncompress.X86_64 (CallerResources linkedRegion completedFamily callerAuthority
  LayoutView BodyRoom bodyAuthority instructions)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsG1Uncompress.X86_64 (DataGrants)
open Crypto.HMACSHA256.X86_64 (savedBase)
open Crypto.X86_64 (read64_write64 byteView_read)

structure ParserView (adx : Bool) (base : Val) (s u : Cpu) : Prop where
  stack : u.regs.get .rsp = s.regs.get .rsp - 368#64
  input : u.regs.get .rdi = s.regs.get .rdi
  scratch : u.regs.get .rsi = (pointSlot s).base
  link : u.mem.readSize .q (u.regs.get .rsp) = CallSite.parser.link base
  shared : ∀ p, (scope adx base s).shared p → u.mem.read p = s.mem.read p

/-- The caller supplies loaded bytes and access permissions at the public layout.
    The placement must work for every initial scratch value and arbitrary input bytes. -/
structure ParserStatic (adx : Bool) (base : Val) (rights : Authority) (s : Cpu) : Prop where
  codeValid : ∀ i, (linkedRegion adx (parserBase base) i).Valid
  loaded : ∀ i, Crypto.X86_64.FieldReplay.loaded ((completedFamily adx (parserBase base)).bytes i)
    ((completedFamily adx (parserBase base)).address i) s
  invalid : canonical (parserBase base + 0x5c3#64) = true
  finite : canonical (parserBase base + 0x1b6#64) = true
  entry : ∀ u, ParserView adx base s u →
    CodeAuthority (instructions adx) (parserBase base) (callerAuthority adx (parserBase base) u rights)
  grants : ∀ u, ParserView adx base s u → u.rip = parserBase base → u.ms = none →
    DataGrants (callerAuthority adx (parserBase base) u rights) BlsG2Uncompress.X86_64.capture u
  first : canonical (s.regs.get .rdi) = true ∧ rights.readable (s.regs.get .rdi)
  placement : ∀ u, ParserView adx base s u → ∀ v, LayoutView adx (parserBase base) u v →
    BodyRoom adx (parserBase base)
      (bodyAuthority u false (callerAuthority adx (parserBase base) u rights))
      (bodyAuthority u true (callerAuthority adx (parserBase base) u rights)) v

variable {adx : Bool} {base : Val} {rights : Authority} {s u t : Cpu} {es : List Event}

theorem parser_view (b : Boundary adx base rights s) (entered : ParserEntered base s u)
    (path : LinkedReplay (wrapperFamily adx base) rights s es u) : ParserView adx base s u :=
  ⟨entered.stack, entered.input, entered.scratch, by rw [entered.memory, entered.stack, read64_write64],
    fun p a => path.keeps_unwritable p (b.readonly p a)⟩

theorem parser_bytes (b : Boundary adx base rights s) (v : ParserView adx base s u) :
    BlsG2Uncompress.X86_64.callerEncoded u = callerEncoded s := by
  ext i hi
  have hit := caller_region_contains_offset (callerInput s) b.inputValid i hi
  unfold BlsG2Uncompress.X86_64.callerEncoded callerEncoded BlsG2Uncompress.ARM64.readMemoryBytes
  simp only [Vector.getElem_ofFn, byteView_read, v.input]
  exact congrArg (fun x => (UInt8.ofBitVec x).toNat) (v.shared _ (.inr (.inl hit)))

theorem child_address (b : Boundary adx base rights s)
    (place : u.regs.get .rsp = s.regs.get .rsp - 368#64) :
    3608 ≤ (u.regs.get .rsp).toNat ∧ (u.regs.get .rsp).toNat % 16 = 8 := by
  have room := b.wrapper.space
  have aligned := b.aligned
  rw [place, BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]
  change 3608 ≤ (s.regs.get .rsp).toNat - 368 ∧ ((s.regs.get .rsp).toNat - 368) % 16 = 8
  omega

theorem parser_admission (b : Boundary adx base rights s) (c : ParserStatic adx base rights s)
    (entered : ParserEntered base s u) (v : ParserView adx base s u) :
    CallerResources adx (parserBase base) rights u := by
  have valid := writable_valid b.wrapper.extent
  have frame : callerFrame u = Core.x86.slot (s.regs.get .rsp) .parser := parser_slice v.stack
  have point : callerOutput u = Core.x86.slot (s.regs.get .rsp) .point :=
    (parser_slot entered).trans (point_slice s)
  have link : callerLink u = Core.x86.slot (s.regs.get .rsp) .link := by
    unfold callerLink
    rw [v.stack]
    exact congrArg (fun x => Region.mk x 8) (childLink_base s).symm
  have input : callerInput u = callerInput s := by simp only [callerInput, v.input]
  have child := child_address b v.stack
  have code (i) : loaded ((completedFamily adx (parserBase base)).bytes i)
      ((completedFamily adx (parserBase base)).address i) u := by
    intro j fit
    have same := v.shared _ (.inr (.inr (.inr (.inl (.inl ⟨i,
      caller_region_contains_offset _ (c.codeValid i) j fit⟩)))))
    change UInt8.ofBitVec (u.mem.read ((linkedRegion adx (parserBase base) i).base + BitVec.ofNat 64 j)) = _
    rw [same]
    exact c.loaded i j fit
  have first : canonical (u.regs.get .rdi) = true ∧
      (callerAuthority adx (parserBase base) u rights).readable (u.regs.get .rdi) := by
    refine ⟨v.input ▸ c.first.1, v.input ▸ c.first.2, .inl (.inl ?_)⟩
    have hit := caller_region_contains_offset (callerInput u) (input.symm ▸ b.inputValid) 0 (by change 0 < 96; decide)
    simpa [callerInput] using hit
  have apart (p : Val) (hit : (callerInput u).Contains p) : ¬(workStack s).Contains p :=
    fun w => b.separate p (.inl w) (.inr (.inl (input ▸ hit)))
  have outside (j : Nat) (fit : j < 96) :
      48 ≤ (u.regs.get .rdi + BitVec.ofNat 64 j - savedBase u).toNat := by
    have area : BlsG2Uncompress.X86_64.saveArea u =
        Crypto.HMACSHA256.regionSlice (workStack s) 3560 48 := by
      change Region.mk (u.regs.get .rsp - 48#64) 48 =
        Region.mk (s.regs.get .rsp - 3976#64 + 3560#64) 48
      rw [v.stack]
      congr 1
      bv_omega
    have held := caller_region_contains_offset (callerInput u) (input.symm ▸ b.inputValid) j fit
    apply Crypto.ARM64.Imported.caller_outside_delta (BlsG2Uncompress.X86_64.saveArea u)
    · rw [area]
      exact Crypto.HMACSHA256.regionSlice_valid _ _ _ valid (by change 3560 + 48 ≤ 3976; decide)
    · rw [area]
      exact fun a => apart _ held (Crypto.HMACSHA256.regionSlice_inside _ _ _ valid
        (by change 3560 + 48 ≤ 3976; decide) _ a)
  refine ⟨⟨by rw [entered.pc, BitVec.add_zero], entered.live, ?_, c.entry _ v,
    c.grants _ v entered.pc entered.live, first, outside⟩, Nat.le_trans (by decide : 1728 ≤ 3608) child.1,
    child.2, ?_, ?_, input.symm ▸ b.inputValid, ?_, ?_, c.codeValid, code, ?_, ?_, c.invalid, c.finite,
    c.placement _ v⟩
  · exact code (.inl (.inl (.inl (.inl (.inl (.inl ()))))))
  · rw [input]; exact b.inputAligned
  · change (callerOutput u).base.toNat % 8 = 0
    rw [point]
    exact Geometry.aligned .x86 _ (by have := b.aligned; omega) b.wrapper.space 3616 (by decide) (by decide)
  · change (callerOutput u).Valid
    rw [point]; exact Core.x86.slot_valid _ valid .point
  · rw [link]; exact Core.x86.slot_valid _ valid .link
  · change (callerFrame u).Disjoint (callerOutput u)
    rw [frame, point]
    exact Core.x86.separate _ valid .parser .point (by decide)
  · intro p owned shared
    have work := parser_exclusive (adx := adx) entered valid p owned
    rcases shared with reads | ret | insns | literal
    · exact apart p reads work
    · rw [link] at ret
      rcases owned with stack | write
      · change (callerFrame u).Contains p at stack
        exact Core.x86.separate _ valid .parser .link (by decide) p ⟨frame ▸ stack, ret⟩
      · change (callerOutput u).Contains p at write
        exact Core.x86.separate _ valid .link .point (by decide) p ⟨ret, point ▸ write⟩
    · exact b.separate p (.inl work) (.inr (.inr (.inr (.inl insns))))
    · exact b.separate p (.inl work) (.inr (.inr (.inr (.inr (.inl ⟨u, literal⟩)))))

#print axioms parser_view
#print axioms parser_bytes
#print axioms child_address
#print axioms parser_admission

end Crypto.BlsG2Decode.X86_64
