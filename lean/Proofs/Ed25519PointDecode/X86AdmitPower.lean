import Proofs.Ed25519PointDecode.X86AdmitChildren

namespace Crypto.Ed25519.PointDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.Keccak256 (byteLength)
open Crypto.X25519.Add (fieldRegion)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Ed25519.PointEncode.ARM64 (slice_valid slice_inside disjointSlices)
open Crypto.Ed25519.FePow.X86_64 (borrowScope Call wrapperArea multiplierArea stackArea outputArea
  inputArea exponentArea returnArea exponentValue)

set_option maxRecDepth 16000

theorem Admission.powerScratch {base : Val} {c : Caller base} {s : Cpu} {i : Fin fieldStages.size}
    {k : Bool} {events : List Event} (a : Admission c s i k events) :
    stackArea (entered i s) = workSlice c 0 232 := by
  have word := congrArg Region.base a.link
  change (entered i s).regs.get .rsp = (storage c.cpu).base + 232#64 at word
  change (⟨(entered i s).regs.get .rsp - 232#64, 232⟩ : Region) = _
  rw [word, BitVec.add_sub_cancel]
  simp [workSlice, Crypto.Ed25519.PointEncode.ARM64.slice]

def powerAuthority {base : Val} (c : Caller base) (u : Cpu) : Authority :=
  ⟨fun p => c.clipped.readable p ∧ (borrowScope (powBase base) u).protected p,
    fun p => c.clipped.writable p ∧ (borrowScope (powBase base) u).exclusive p,
    fun p => c.clipped.executable p ∧ ((wrapperArea (powBase base)).Contains p ∨
      (multiplierArea (powBase base)).Contains p)⟩

set_option maxHeartbeats 4000000 in
def Admission.powerCall {base : Val} {c : Caller base} {s : Cpu} {i : Fin fieldStages.size}
    {k : Bool} {events : List Event} (a : Admission c s i k events) (kind : (stageAt i).operation = .pow)
    (exponent : exponentValue (entered i s) < 2^255) : Call (powBase base) := by
  let u := entered i s
  let l := leftSlot i k
  let r := rightSlot i
  let d := destinationSlot i
  have h := validSlots i k
  have binary : (stageAt i).operation ≠ .freeze := by rw [kind]; decide
  have wrap : wrapperArea (powBase base) = Routine.area .pow base := rfl
  have mulAddr : (multiplierArea (powBase base)).base = mulBase base := by
    unfold multiplierArea powBase mulBase
    rw [BitVec.add_assoc]
    rfl
  have mul : multiplierArea (powBase base) = Routine.area .mul base := by
    refine congrArg (fun q : Val => (⟨q, byteLength (Routine.image .mul)⟩ : Region)) mulAddr
  have st : stackArea u = workSlice c 0 232 := a.powerScratch
  have ret : returnArea u = workSlice c 232 8 := a.link
  have src : inputArea u = l.area c := (congrArg fieldRegion a.left).trans (l.field c)
  have exp : exponentArea u = r.area c := (congrArg fieldRegion (a.right binary)).trans (r.field c)
  have dst : outputArea u = d.area c := (congrArg fieldRegion (a.destBinary binary)).trans (d.field c)
  have wrapperGrant p (h : (wrapperArea (powBase base)).Contains p) :=
    c.codeAccess .pow p (wrap ▸ h)
  have multiplyGrant p (h : (multiplierArea (powBase base)).Contains p) :=
    c.codeAccess .mul p (mul ▸ h)
  have stackR := c.workRead (by decide : 0 + 232 ≤ 648) (by decide)
  have stackW := c.workWrite (by decide : 0 + 232 ≤ 648) (by decide)
  have returnR := c.workRead (by decide : 232 + 8 ≤ 648) (by decide)
  have leftR := l.readGrant c h.1 h.2.2.2.1
  have exponentR := r.readGrant c h.2.1 h.2.2.2.2.1
  have outputW := d.writeGrant c h.2.2.1 h.2.2.2.2.2.1
  refine {
    cpu := u
    auth := powerAuthority c u
    entry := a.landing (r := .pow) (congrArg FieldOperation.routine kind)
    live := a.dispatch.live
    wrapper := a.code .pow
    wrapperCode := ?_
    multiplier := by rw [mulAddr]; exact a.code .mul
    multiplierCode := ?_
    wrapperValid := wrap.symm ▸ Routine.valid .pow c.linkedValid
    multiplierValid := mul.symm ▸ Routine.valid .mul c.linkedValid
    inputValid := src.symm ▸ l.extent c h.1
    exponentValid := exp.symm ▸ r.extent c h.2.1
    outputValid := dst.symm ▸ d.extent c h.2.2.1
    returnValid := ret.symm ▸ slice_valid c.storageValid (by decide : 232 + 8 ≤ 648) (by decide)
    inputAligned := congrArg (fun region : Region => region.base.toNat % 8) src |>.trans (l.aligned c h.1)
    exponentAligned := congrArg (fun region : Region => region.base.toNat % 8) exp |>.trans (r.aligned c h.2.1)
    outputAligned := congrArg (fun region : Region => region.base.toNat % 8) dst |>.trans (d.aligned c h.2.2.1)
    stackFits := ?_
    returnPC := a.returnCanonical
    codePC := fun p code => code.elim (fun h => (wrapperGrant p h).1) (fun h => (multiplyGrant p h).1)
    dataPC := ?_
    exponentFits := exponent
    stackInput := by rw [st, src]; exact Slot.workApart c h.1 (by decide) (by decide)
    stackExponent := by rw [st, exp]; exact Slot.workApart c h.2.1 (by decide) (by decide)
    stackOutput := by rw [st, dst]; exact Slot.workApart c h.2.2.1 (by decide) (by decide)
    stackReturn := by
      rw [st, ret]
      exact disjointSlices c.storageValid (by decide : 0 + 232 ≤ 648) (by decide : 232 + 8 ≤ 648)
        (by decide) (by decide) (by decide)
    stackCode := by rw [st, wrap]; exact c.workCodeApart .pow (by decide) (by decide)
    stackMultiplier := by rw [st, mul]; exact c.workCodeApart .mul (by decide) (by decide)
    outputInput := by
      rw [dst, src]
      exact Slot.apart c h.2.2.1 h.1 h.2.2.2.2.2.1 h.2.2.2.1 (Ne.symm h.2.2.2.2.2.2.1)
    outputExponent := by
      rw [dst, exp]
      exact Slot.apart c h.2.2.1 h.2.1 h.2.2.2.2.2.1 h.2.2.2.2.1 (Ne.symm (h.2.2.2.2.2.2.2 binary))
    outputReturn := by
      rw [dst, ret]
      exact fun p hit => Slot.workApart c h.2.2.1 (by decide : 232 + 8 ≤ 240) (by decide) p hit.symm
    outputCode := by rw [dst, wrap]; exact Slot.codeApart c h.2.2.1 h.2.2.2.2.2.1 .pow
    outputMultiplier := by rw [dst, mul]; exact Slot.codeApart c h.2.2.1 h.2.2.2.2.2.1 .mul
    stackRead := fun p h => ⟨(stackR p (st ▸ h)).2, .inr (.inl h)⟩
    stackWrite := fun p h => ⟨(stackW p (st ▸ h)).2, .inl h⟩
    returnRead := fun p h => ⟨(returnR p (ret ▸ h)).2, .inl (.inr (.inr (.inl h)))⟩
    inputRead := fun p h => ⟨(leftR p (src ▸ h)).2, .inl (.inr (.inr (.inr (.inl h))))⟩
    exponentRead := fun p h => ⟨(exponentR p (exp ▸ h)).2, .inl (.inr (.inr (.inr (.inr h))))⟩
    outputWrite := fun p h => ⟨(outputW p (dst ▸ h)).2, .inr h⟩
    permissions := ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => .inl (h.2.imp_right Or.inl)⟩ }
  · refine ⟨?_, fun p executable write => (c.text .pow).separate p executable.1 write.1⟩
    intro j fit
    have extent := Routine.valid .pow c.linkedValid
    have inside := caller_region_contains_offset _ extent j fit
    have rights := (c.text .pow).code j fit
    exact ⟨rights.1, rights.2, .inl (wrap.symm ▸ inside)⟩
  · refine ⟨?_, fun p executable write => (c.text .mul).separate p executable.1 write.1⟩
    intro j fit
    rw [mulAddr]
    have extent := Routine.valid .mul c.linkedValid
    have inside := caller_region_contains_offset _ extent j fit
    have rights := (c.text .mul).code j fit
    exact ⟨rights.1, rights.2, .inr (mul.symm ▸ inside)⟩
  · have word := congrArg Region.base ret
    change u.regs.get .rsp = (storage c.cpu).base + 232#64 at word
    rw [word]
    have extent := c.storageValid
    change (storage c.cpu).base.toNat + 648 ≤ 2^64 at extent
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 232 < 2^64)]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · intro p seen
    rcases seen with (w | m | link | start | exp') | (scratch | output)
    · exact (wrapperGrant p w).1
    · exact (multiplyGrant p m).1
    · exact (returnR p (ret ▸ link)).1
    · exact (leftR p (src ▸ start)).1
    · exact (exponentR p (exp ▸ exp')).1
    · exact (stackR p (st ▸ scratch)).1
    · exact (outputW p (dst ▸ output)).1

end Crypto.Ed25519.PointDecode.X86_64
