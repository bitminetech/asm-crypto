import Proofs.BlsG2Compress.X86AfterBytes

namespace Crypto.BlsG2Compress.X86_64

open X86 Crypto.Baseline
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFp2SignBit.X86_64.StandardCall (childAuthority child_scoped)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint stackRegion_slice)
open Crypto.BlsFpNeg (ofLE_words)

local notation "Sign" => Crypto.BlsFp2SignBit.X86_64.StandardCall.Invocation
local notation "signInput" => Crypto.BlsFp2SignBit.X86_64.StandardCall.inputRegion
local notation "signOutput" => Crypto.BlsFp2SignBit.X86_64.StandardCall.outputRegion
local notation "signWide" => Crypto.BlsFp2SignBit.X86_64.StandardCall.wideStack
local notation "signOwned" => Crypto.BlsFp2SignBit.X86_64.StandardCall.ownedStack
local notation "signLink" => Crypto.BlsFp2SignBit.X86_64.StandardCall.linkRegion
local notation "signScope" => Crypto.BlsFp2SignBit.X86_64.StandardCall.scope
local notation "signPool" => Crypto.BlsFp2SignBit.X86_64.StandardCall.constantPool
local notation "signChildPool" => Crypto.BlsFp2SignBit.X86_64.StandardCall.childPool
local notation "component" => Crypto.BlsFp2SignBit.X86_64.StandardCall.coefficient

def signEntry (s : Cpu) := entered .signBit s

def signFrame (s : Cpu) : Region := regionSlice (frame s) 1168 352

theorem sign_bit_multiply (base : Val) :
    Crypto.BlsFpCanonical.X86_64.StandardCall.multiplyBase
        (Crypto.BlsFpSignBit.X86_64.StandardCall.canonicalBase (Crypto.BlsFp2SignBit.X86_64.StandardCall.signBase (Callee.signBit.base base))) =
      Crypto.BlsFpCanonical.X86_64.StandardCall.multiplyBase (Crypto.BlsFpToBytes.X86_64.StandardCall.canonicalBase (Callee.toHigh.base base)) := by
  change base + BitVec.ofInt 64 x86SignBitDelta + BitVec.ofInt 64 Crypto.BlsFp2SignBit.x86SignDelta +
      BitVec.ofInt 64 Crypto.BlsFpSignBit.Standard.x86CanonicalDelta + BitVec.ofInt 64 Crypto.BlsFpCanonical.Standard.x86MulDelta =
    base + BitVec.ofInt 64 x86ToBytesDelta + BitVec.ofInt 64 Crypto.BlsFpToBytes.Standard.x86CanonicalDelta +
      BitVec.ofInt 64 Crypto.BlsFpCanonical.Standard.x86MulDelta
  simp only [BitVec.add_assoc]
  congr 1

theorem sign_pool (base : Val) : signChildPool (Callee.signBit.base base) = modulusArea base := by
  change Crypto.BlsFpSignBit.X86_64.StandardCall.childConstantsRegion
    (Crypto.BlsFp2SignBit.X86_64.StandardCall.signBase (Callee.signBit.base base)) = _
  unfold Crypto.BlsFpSignBit.X86_64.StandardCall.childConstantsRegion Crypto.BlsFpCanonical.X86_64.StandardCall.constantsRegion
  rw [sign_bit_multiply, to_bytes_multiply]
  rfl

theorem sign_lower {origin s : Cpu} (atStack : stack s = stack origin - 272#64) : signWide s = signFrame origin := by
  change (⟨stack s - 344#64, 352⟩ : Region) = _
  rw [atStack, BitVec.sub_sub, signFrame, frame, stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem sign_own {origin s : Cpu} (atStack : stack s = stack origin - 272#64) : signOwned s = spill origin 344 := by
  unfold Crypto.BlsFp2SignBit.X86_64.StandardCall.ownedStack
  rw [sign_lower atStack, signFrame, regionSlice, BitVec.add_zero]
  rfl

theorem sign_link {origin s : Cpu} (atStack : stack s = stack origin - 272#64) : signLink s = nestedLink origin := by
  unfold Crypto.BlsFp2SignBit.X86_64.StandardCall.linkRegion
  rw [sign_lower atStack, signFrame, nestedLink]
  simp only [regionSlice, BitVec.add_assoc]
  rfl

structure SignEntry {base : Val} (c : Invocation base) (s : Cpu) : Prop where
  pc : s.rip = Callee.signBit.base base
  live : s.ms = none
  top : stack s = stack c.cpu - 272#64
  aligned : (stack s).toNat % 16 = 8
  input : signInput s = affineY c.cpu
  output : signOutput s = signArea c.cpu
  link : s.mem.readSize .q (stack s) = Callee.signBit.resume base
  canonical : Crypto.BlsG2Neg.ValidCoordinate (readCoordinate s (affineY c.cpu).base)

theorem sign_y_slot (origin : Cpu) :
    (affineY origin).base + 48#64 = (regionSlice (frame origin) 1664 48).base := by
  unfold affineY regionSlice
  rw [BitVec.add_assoc]
  rfl

theorem sign_y_kept {base : Val} (c : Invocation base) {s : Cpu}
    (cur : Cursor base c.cpu s 173) :
    readCoordinate (signEntry s) (affineY c.cpu).base = readCoordinate s (affineY c.cpu).base := by
  have atOffset (i : Nat) (start : 1520 ≤ i) (fits : i+48 ≤ 1784) :
      readLimbs (signEntry s).mem (regionSlice (frame c.cpu) i 48).base =
        readLimbs s.mem (regionSlice (frame c.cpu) i 48).base := by
    apply limbs_agree _ (regionSlice_valid _ i 48 (frame_valid c) fits)
    intro p held
    exact nested_link_unchanged c (child := .signBit) cur p (fun h =>
      regionSlices_disjoint _ 1512 8 i 48 (frame_valid c) start fits p ⟨h,held⟩)
  have lo := atOffset 1616 (by decide) (by decide)
  have hi := atOffset 1664 (by decide) (by decide)
  change readLimbs (signEntry s).mem (affineY c.cpu).base = readLimbs s.mem (affineY c.cpu).base at lo
  unfold readCoordinate
  rw [lo, sign_y_slot, hi]

theorem sign_entered {base : Val} (c : Invocation base) {s : Cpu} (cur : Cursor base c.cpu s 173)
    (valid : Crypto.BlsG2Neg.ValidCoordinate (readCoordinate s (affineY c.cpu).base)) :
    SignEntry c (signEntry s) := by
  have call := enter_effect .signBit base s cur.pc cur.live (c.childCanonical .signBit)
  refine ⟨call.pc,call.live,field_launch c (child := .signBit) cur,child_stack_aligned c (child := .signBit) cur,
    ?_,?_,link_read .signBit c cur,(sign_y_kept c cur).symm ▸ valid⟩
  · change (⟨(entered .signBit s).regs.get .rdi,96⟩ : Region) = _
    rw [call.first]
    change (⟨stack s + 96#64,96⟩ : Region) = _
    rw [cur.stack,affine_y_eq]
  · change (⟨(entered .signBit s).regs.get .rsi,8⟩ : Region) = _
    rw [call.second]
    change (⟨stack s + 192#64,8⟩ : Region) = _
    rw [cur.stack,sign_area_eq]

private theorem sign_owned_or_link {base : Val} (c : Invocation base) (p : Val)
    (wide : (signFrame c.cpu).Contains p) :
    (spill c.cpu 344).Contains p ∨ (nestedLink c.cpu).Contains p := by
  by_cases owned : (spill c.cpu 344).Contains p
  · exact .inl owned
  · apply Or.inr
    have valid := frame_valid c
    change (frame c.cpu).base.toNat + 1784 ≤ 2^64 at valid
    change ¬(regionSlice (frame c.cpu) 1168 344).Contains p at owned
    change (regionSlice (frame c.cpu) 1512 8).Contains p
    unfold signFrame at wide
    unfold Region.Contains regionSlice at owned wide ⊢
    have low : (frame c.cpu).base.toNat + 1168 < 2^64 := by omega
    have high : (frame c.cpu).base.toNat + 1512 < 2^64 := by omega
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
      Nat.mod_eq_of_lt (by simpa only [Nat.reducePow] using low),
      Nat.mod_eq_of_lt (by simpa only [Nat.reducePow] using high)] at owned wide ⊢
    omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6800000 in
noncomputable def signInvocation {base : Val} {c : Invocation base} {s : Cpu} (e : SignEntry c s)
    (ctx : Context c s) : Sign (Callee.signBit.base base) := by
  let address := Callee.signBit.base base
  let grants := signScope address s
  let auth := childAuthority c.authority grants
  have wide := sign_lower e.top
  have own := sign_own e.top
  have link := sign_link e.top
  have literal := constants_stable c ctx.stable
  have stackInside (p : Val) (h : (signWide s).Contains p) : (frame c.cpu).Contains p :=
    regionSlice_inside _ _ _ (frame_valid c) (by decide : 1168+352 ≤ 1784) p
      (by change (signFrame c.cpu).Contains p; rwa [← wide])
  have ownInside (p : Val) (h : (signOwned s).Contains p) : (frame c.cpu).Contains p :=
    regionSlice_inside _ 1168 344 (frame_valid c) (by decide : 1168+344 ≤ 1784) p
      (by change (spill c.cpu 344).Contains p; rwa [← own])
  have inputInside (p : Val) (h : (signInput s).Contains p) : (frame c.cpu).Contains p :=
    regionSlice_inside _ 1616 96 (frame_valid c) (by decide : 1616+96 ≤ 1784) p
      (by change (affineY c.cpu).Contains p; rwa [← e.input])
  have outputInside (p : Val) (h : (signOutput s).Contains p) : (frame c.cpu).Contains p :=
    regionSlice_inside _ 1712 8 (frame_valid c) (by decide : 1712+8 ≤ 1784) p
      (by change (signArea c.cpu).Contains p; rwa [← e.output])
  have coeffLow : (component s false).base = (affineY c.cpu).base := by
    change (signInput s).base + 0#64 = _
    rw [e.input, BitVec.add_zero]
  have coeffHigh : (component s true).base = (affineY c.cpu).base + 48#64 := by
    change (signInput s).base + 48#64 = _
    rw [e.input]
  refine {
    cpu := s, authority := auth, pc := e.pc, live := e.live
    images := fun r => ctx.loaded (.sign r)
    imageValid := fun r => c.validCode (.sign r)
    stackValid := wide.symm ▸ regionSlice_valid _ 1168 352 (frame_valid c) (by decide : 1168+352 ≤ 1784)
    inputValid := e.input.symm ▸ regionSlice_valid _ 1616 96 (frame_valid c) (by decide : 1616+96 ≤ 1784)
    outputValid := e.output.symm ▸ regionSlice_valid _ 1712 8 (frame_valid c) (by decide : 1712+8 ≤ 1784)
    childConstantsValid := (sign_pool base).symm ▸ literal.modulusValid
    constantsValid := literal.signValid
    stackAlign := e.aligned
    inputAlign := by rw [e.input,affine_y_eq]; exact workspace_aligned c 96#64 (by decide)
    outputAlign := by rw [e.output,sign_area_eq]; exact workspace_aligned c 192#64 (by decide)
    childConstantAlign := by rw [sign_pool]; exact literal.modulusAligned
    constantAlign := literal.signAligned
    stackInput := ?_
    stackOutput := ?_
    stackChildConstants := fun p h => c.noConstantWrite p (.inr (stackInside p h.1)) (.inr (.inr (.inr h.2)))
    stackConstants := fun p h => c.noConstantWrite p (.inr (stackInside p h.1)) (.inr (.inr (.inl h.2)))
    stackImages := fun r p h => c.noCodeWrite p (.inr (stackInside p h.1)) ⟨.sign r,h.2⟩
    outputImages := fun r p h => c.noCodeWrite p (.inr (outputInside p h.1)) ⟨.sign r,h.2⟩
    outputInput := ?_
    outputChildConstants := fun p h => c.noConstantWrite p (.inr (outputInside p h.1)) (.inr (.inr (.inr h.2)))
    outputConstants := fun p h => c.noConstantWrite p (.inr (outputInside p h.1)) (.inr (.inr (.inl h.2)))
    imageRights := fun r p h => ⟨(image_exec_at c (.sign r) p h).1,
      (image_exec_at c (.sign r) p h).2, .inl (.inl ⟨r,h⟩)⟩
    codeReadOnly := fun p executable writable => (c.codeRights .wrapper).separate p executable.1 writable.1
    readInput := fun p h => ⟨(c.readFrame p (inputInside p h)).1, (c.readFrame p (inputInside p h)).2,
      .inl (.inr (.inr (.inr (.inl h))))⟩
    readChildConstants := fun p h => ⟨(c.readConstants p (.inr (.inr (.inr h)))).1,
      (c.readConstants p (.inr (.inr (.inr h)))).2, .inl (.inr (.inr (.inr (.inr h))))⟩
    readConstants := fun p h => ⟨(c.readConstants p (.inr (.inr (.inl h)))).1,
      (c.readConstants p (.inr (.inr (.inl h)))).2, .inl (.inr (.inl h))⟩
    readStack := ?_
    writeStack := fun p h => ⟨(c.writeFrame p (ownInside p h)).1, (c.writeFrame p (ownInside p h)).2,.inl h⟩
    writeOutput := fun p h => ⟨(c.writeFrame p (outputInside p h)).1, (c.writeFrame p (outputInside p h)).2,.inr h⟩
    returnCanonical := ?_
    lowCanonical := ?_
    highCanonical := ?_
    parentModulus := literal.signModulus
    modulusImage := by rw [sign_bit_multiply,to_bytes_multiply]; exact literal.modulusValue
    inverseImage := ?_
    permissions := child_scoped _ _ }
  · rw [wide,e.input]
    exact regionSlices_disjoint _ 1168 352 1616 96 (frame_valid c) (by decide) (by decide : 1616+96 ≤ 1784)
  · rw [wide,e.output]
    exact regionSlices_disjoint _ 1168 352 1712 8 (frame_valid c) (by decide) (by decide : 1712+8 ≤ 1784)
  · rw [e.output,e.input]
    intro p held
    exact regionSlices_disjoint _ 1616 96 1712 8 (frame_valid c) (by decide) (by decide : 1712+8 ≤ 1784)
      p ⟨held.2,held.1⟩
  · intro p h
    have auth := c.readFrame p (stackInside p h)
    refine ⟨auth.1,auth.2,?_⟩
    rcases sign_owned_or_link c p (wide ▸ h) with owned | incoming
    · exact .inr (.inl (own.symm ▸ owned))
    · exact .inl (.inr (.inr (.inl (link.symm ▸ incoming))))
  · change canonical (s.mem.readSize .q (stack s)) = true
    rw [e.link]
    exact return_link_canonical .signBit c
  · rw [coeffLow]
    have h : Crypto.BlsFpNeg.Valid (readLimbs s.mem (affineY c.cpu).base).bytes := e.canonical.1
    simpa only [Crypto.BlsFpNeg.Valid,ofLE_words] using h
  · rw [coeffHigh]
    have h : Crypto.BlsFpNeg.Valid (readLimbs s.mem ((affineY c.cpu).base + 48#64)).bytes := e.canonical.2
    simpa only [Crypto.BlsFpNeg.Valid,ofLE_words] using h
  · rw [sign_bit_multiply,to_bytes_multiply]
    unfold Crypto.BlsFpMul.X86_64.StandardCall.constantWord
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    exact literal.inverseValue

theorem signInvocation_cpu {base : Val} {c : Invocation base} {s : Cpu} (e : SignEntry c s)
    (ctx : Context c s) : (signInvocation e ctx).cpu = s := rfl

theorem signInvocation_authority {base : Val} {c : Invocation base} {s : Cpu} (e : SignEntry c s)
    (ctx : Context c s) :
    (signInvocation e ctx).authority = childAuthority c.authority (signScope (Callee.signBit.base base) s) := rfl

end Crypto.BlsG2Compress.X86_64
