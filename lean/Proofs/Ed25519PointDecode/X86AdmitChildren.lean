import Proofs.Ed25519PointDecode.X86AdmitDispatch

namespace Crypto.Ed25519.PointDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.Keccak256 (byteLength)
open Crypto.X25519.Add (fieldRegion)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_valid slice_inside disjointSlices alignedOffset)

theorem Admission.destBinary {base : Val} {c : Caller base} {s : Cpu} {i : Fin fieldStages.size}
    {k : Bool} {events : List Event} (a : Admission c s i k events)
    (kind : (stageAt i).operation ≠ .freeze) :
    (entered i s).regs.get .rdx = ((destinationSlot i).area c).base := by
  simpa only [destinationRegister, if_neg kind] using a.destination

theorem Admission.destFreeze {base : Val} {c : Caller base} {s : Cpu} {i : Fin fieldStages.size}
    {k : Bool} {events : List Event} (a : Admission c s i k events)
    (kind : (stageAt i).operation = .freeze) :
    (entered i s).regs.get .rsi = ((destinationSlot i).area c).base := by
  simpa only [destinationRegister, if_pos kind] using a.destination

theorem Admission.mulScratch {base : Val} {c : Caller base} {s : Cpu} {i : Fin fieldStages.size}
    {k : Bool} {events : List Event} (a : Admission c s i k events) :
    Crypto.Ed25519.FeMul.X86_64.scratchRegion (entered i s) = workSlice c 160 72 := by
  have word := congrArg Region.base a.link
  change (entered i s).regs.get .rsp = (storage c.cpu).base + 232#64 at word
  change (⟨(entered i s).regs.get .rsp - 72#64, 72⟩ : Region) = _
  rw [word]
  congr 1
  change (storage c.cpu).base + 232#64 - 72#64 = (storage c.cpu).base + 160#64
  bv_omega

theorem Caller.workCodeApart {base : Val} (c : Caller base) (r : Routine)
    {off count : Nat} (fit : off + count ≤ 648) (positive : 0 < count) :
    (workSlice c off count).Disjoint (r.area base) :=
  fun p h => c.stackSeparate p (slice_inside c.storageValid fit positive p h.1)
    (.inl (r.inside c.linkedValid p h.2))

set_option maxRecDepth 16000

def Admission.addCall {base : Val} {c : Caller base} {s : Cpu} {i : Fin fieldStages.size}
    {k : Bool} {events : List Event} (a : Admission c s i k events) (kind : (stageAt i).operation = .add) :
    Crypto.Ed25519.Add.X86_64.Standard.Invocation (addBase base) := by
  have binary : (stageAt i).operation ≠ .freeze := by rw [kind]; decide
  let u := entered i s
  let l := leftSlot i k
  let d := destinationSlot i
  have h := validSlots i k
  have atCode : Crypto.Ed25519.Add.X86_64.Standard.codeRegion (addBase base) = Routine.area .add base := by
    change (⟨addBase base, _⟩ : Region) = ⟨addBase base, byteLength (Routine.image .add)⟩
    congr 1
  have link : Crypto.Ed25519.Add.X86_64.Standard.stackRegion u = workSlice c 232 8 := a.link
  have left : fieldRegion (Crypto.Ed25519.Add.X86_64.leftAddr u) = l.area c :=
    (congrArg fieldRegion a.left).trans (l.field c)
  have result : fieldRegion (Crypto.Ed25519.Add.X86_64.resultAddr u) = d.area c :=
    (congrArg fieldRegion (a.destBinary binary)).trans (d.field c)
  let r := rightSlot i
  have right : fieldRegion (Crypto.Ed25519.Add.X86_64.rightAddr u) = r.area c :=
    (congrArg fieldRegion (a.right binary)).trans (r.field c)
  refine {
    cpu := u
    authority := c.clipped
    pc := a.landing (r := .add) (congrArg FieldOperation.routine kind)
    code := a.code .add
    live := a.dispatch.live
    stackAligned := a.stackAligned
    resultAligned := congrArg (fun region : Region => region.base.toNat % 8) result |>.trans
      (d.aligned c h.2.2.1)
    leftAligned := congrArg (fun region : Region => region.base.toNat % 8) left |>.trans
      (l.aligned c h.1)
    rightAligned := congrArg (fun region : Region => region.base.toNat % 8) right |>.trans
      (r.aligned c h.2.1)
    returnCanonical := a.returnCanonical
    codeExtent := atCode.symm ▸ Routine.valid .add c.linkedValid
    linkExtent := link.symm ▸ slice_valid c.storageValid (by decide : 232 + 8 ≤ 648) (by decide)
    resultExtent := result.symm ▸ d.extent c h.2.2.1
    leftExtent := left.symm ▸ l.extent c h.1
    rightExtent := right.symm ▸ r.extent c h.2.1
    separatesLeft := by
      rw [result, left]
      exact Slot.apart c h.2.2.1 h.1 h.2.2.2.2.2.1 h.2.2.2.1 (Ne.symm h.2.2.2.2.2.2.1)
    separatesRight := by
      rw [result, right]
      exact Slot.apart c h.2.2.1 h.2.1 h.2.2.2.2.2.1 h.2.2.2.2.1 (Ne.symm (h.2.2.2.2.2.2.2 binary))
    separatesCode := by rw [result, atCode]; exact Slot.codeApart c h.2.2.1 h.2.2.2.2.2.1 .add
    separatesLink := by
      rw [result, link]
      exact fun p found => Slot.workApart c h.2.2.1 (by decide : 232 + 8 ≤ 240) (by decide) p found.symm
    codeAccess := atCode.symm ▸ c.codeAccess .add
    linkAccess := link.symm ▸ c.workRead (by decide : 232 + 8 ≤ 648) (by decide)
    leftAccess := left.symm ▸ l.readGrant c h.1 h.2.2.2.1
    rightAccess := right.symm ▸ r.readGrant c h.2.1 h.2.2.2.2.1
    writable := result.symm ▸ d.writeGrant c h.2.2.1 h.2.2.2.2.2.1 }

def Admission.subCall {base : Val} {c : Caller base} {s : Cpu} {i : Fin fieldStages.size}
    {k : Bool} {events : List Event} (a : Admission c s i k events) (kind : (stageAt i).operation = .sub) :
    Crypto.Ed25519.Sub.X86_64.Standard.Invocation (subBase base) := by
  have binary : (stageAt i).operation ≠ .freeze := by rw [kind]; decide
  let u := entered i s
  let l := leftSlot i k
  let d := destinationSlot i
  have h := validSlots i k
  have atCode : Crypto.Ed25519.Sub.X86_64.Standard.codeRegion (subBase base) = Routine.area .sub base := by
    change (⟨subBase base, _⟩ : Region) = ⟨subBase base, byteLength (Routine.image .sub)⟩
    congr 1
  have link : Crypto.Ed25519.Sub.X86_64.Standard.stackRegion u = workSlice c 232 8 := a.link
  have left : fieldRegion (Crypto.Ed25519.Sub.X86_64.leftAddr u) = l.area c :=
    (congrArg fieldRegion a.left).trans (l.field c)
  have result : fieldRegion (Crypto.Ed25519.Sub.X86_64.resultAddr u) = d.area c :=
    (congrArg fieldRegion (a.destBinary binary)).trans (d.field c)
  let r := rightSlot i
  have right : fieldRegion (Crypto.Ed25519.Sub.X86_64.rightAddr u) = r.area c :=
    (congrArg fieldRegion (a.right binary)).trans (r.field c)
  refine {
    cpu := u
    authority := c.clipped
    pc := a.landing (r := .sub) (congrArg FieldOperation.routine kind)
    code := a.code .sub
    live := a.dispatch.live
    stackAligned := a.stackAligned
    resultAligned := congrArg (fun region : Region => region.base.toNat % 8) result |>.trans
      (d.aligned c h.2.2.1)
    leftAligned := congrArg (fun region : Region => region.base.toNat % 8) left |>.trans
      (l.aligned c h.1)
    rightAligned := congrArg (fun region : Region => region.base.toNat % 8) right |>.trans
      (r.aligned c h.2.1)
    returnCanonical := a.returnCanonical
    codeExtent := atCode.symm ▸ Routine.valid .sub c.linkedValid
    linkExtent := link.symm ▸ slice_valid c.storageValid (by decide : 232 + 8 ≤ 648) (by decide)
    resultExtent := result.symm ▸ d.extent c h.2.2.1
    leftExtent := left.symm ▸ l.extent c h.1
    rightExtent := right.symm ▸ r.extent c h.2.1
    separatesLeft := by
      rw [result, left]
      exact Slot.apart c h.2.2.1 h.1 h.2.2.2.2.2.1 h.2.2.2.1 (Ne.symm h.2.2.2.2.2.2.1)
    separatesRight := by
      rw [result, right]
      exact Slot.apart c h.2.2.1 h.2.1 h.2.2.2.2.2.1 h.2.2.2.2.1 (Ne.symm (h.2.2.2.2.2.2.2 binary))
    separatesCode := by rw [result, atCode]; exact Slot.codeApart c h.2.2.1 h.2.2.2.2.2.1 .sub
    separatesLink := by
      rw [result, link]
      exact fun p found => Slot.workApart c h.2.2.1 (by decide : 232 + 8 ≤ 240) (by decide) p found.symm
    codeAccess := atCode.symm ▸ c.codeAccess .sub
    linkAccess := link.symm ▸ c.workRead (by decide : 232 + 8 ≤ 648) (by decide)
    leftAccess := left.symm ▸ l.readGrant c h.1 h.2.2.2.1
    rightAccess := right.symm ▸ r.readGrant c h.2.1 h.2.2.2.2.1
    writable := result.symm ▸ d.writeGrant c h.2.2.1 h.2.2.2.2.2.1 }

def Admission.mulCall {base : Val} {c : Caller base} {s : Cpu} {i : Fin fieldStages.size}
    {k : Bool} {events : List Event} (a : Admission c s i k events) (kind : (stageAt i).operation = .mul) :
    Crypto.Ed25519.FeMul.X86_64.Standard.Invocation (mulBase base) := by
  have binary : (stageAt i).operation ≠ .freeze := by rw [kind]; decide
  let u := entered i s
  let l := leftSlot i k
  let d := destinationSlot i
  have h := validSlots i k
  have atCode : Crypto.Ed25519.FeMul.X86_64.codeRegion (mulBase base) = Routine.area .mul base := by
    change (⟨mulBase base, _⟩ : Region) = ⟨mulBase base, byteLength (Routine.image .mul)⟩
    congr 1
  have link : Crypto.Ed25519.FeMul.X86_64.stackRegion u = workSlice c 232 8 := a.link
  have left : fieldRegion (Crypto.Ed25519.FeMul.X86_64.leftAddr u) = l.area c :=
    (congrArg fieldRegion a.left).trans (l.field c)
  have result : fieldRegion (Crypto.Ed25519.FeMul.X86_64.resultAddr u) = d.area c :=
    (congrArg fieldRegion (a.destBinary binary)).trans (d.field c)
  let r := rightSlot i
  have right : fieldRegion (Crypto.Ed25519.FeMul.X86_64.rightAddr u) = r.area c :=
    (congrArg fieldRegion (a.right binary)).trans (r.field c)
  refine {
    cpu := u
    authority := c.clipped
    pc := a.landing (r := .mul) (congrArg FieldOperation.routine kind)
    code := a.code .mul
    live := a.dispatch.live
    stackAligned := a.stackAligned
    resultAligned := congrArg (fun region : Region => region.base.toNat % 8) result |>.trans
      (d.aligned c h.2.2.1)
    leftAligned := congrArg (fun region : Region => region.base.toNat % 8) left |>.trans
      (l.aligned c h.1)
    rightAligned := congrArg (fun region : Region => region.base.toNat % 8) right |>.trans
      (r.aligned c h.2.1)
    returnCanonical := a.returnCanonical
    codeExtent := atCode.symm ▸ Routine.valid .mul c.linkedValid
    linkExtent := link.symm ▸ slice_valid c.storageValid (by decide : 232 + 8 ≤ 648) (by decide)
    resultExtent := result.symm ▸ d.extent c h.2.2.1
    leftExtent := left.symm ▸ l.extent c h.1
    rightExtent := right.symm ▸ r.extent c h.2.1
    scratchExtent := a.mulScratch.symm ▸ slice_valid c.storageValid (by decide : 160 + 72 ≤ 648) (by decide)
    scratchCode := by rw [a.mulScratch, atCode]; exact c.workCodeApart .mul (by decide) (by decide)
    scratchLink := by
      rw [a.mulScratch, link]
      exact disjointSlices c.storageValid (by decide : 160 + 72 ≤ 648) (by decide : 232 + 8 ≤ 648)
        (by decide) (by decide) (by decide)
    scratchLeft := by rw [a.mulScratch, left]; exact Slot.workApart c h.1 (by decide) (by decide)
    scratchRight := by rw [a.mulScratch, right]; exact Slot.workApart c h.2.1 (by decide) (by decide)
    scratchOutput := by rw [a.mulScratch, result]; exact Slot.workApart c h.2.2.1 (by decide) (by decide)
    scratchRead := a.mulScratch.symm ▸ c.workRead (by decide : 160 + 72 ≤ 648) (by decide)
    scratchWrite := a.mulScratch.symm ▸ c.workWrite (by decide : 160 + 72 ≤ 648) (by decide)
    separateLeft := by
      rw [result, left]
      exact Slot.apart c h.2.2.1 h.1 h.2.2.2.2.2.1 h.2.2.2.1 (Ne.symm h.2.2.2.2.2.2.1)
    separateRight := by
      rw [result, right]
      exact Slot.apart c h.2.2.1 h.2.1 h.2.2.2.2.2.1 h.2.2.2.2.1 (Ne.symm (h.2.2.2.2.2.2.2 binary))
    separatesCode := by rw [result, atCode]; exact Slot.codeApart c h.2.2.1 h.2.2.2.2.2.1 .mul
    separatesLink := by
      rw [result, link]
      exact fun p found => Slot.workApart c h.2.2.1 (by decide : 232 + 8 ≤ 240) (by decide) p found.symm
    codeAccess := atCode.symm ▸ c.codeAccess .mul
    linkAccess := link.symm ▸ c.workRead (by decide : 232 + 8 ≤ 648) (by decide)
    leftAccess := left.symm ▸ l.readGrant c h.1 h.2.2.2.1
    rightAccess := right.symm ▸ r.readGrant c h.2.1 h.2.2.2.2.1
    writable := result.symm ▸ d.writeGrant c h.2.2.1 h.2.2.2.2.2.1 }

def Admission.freezeCall {base : Val} {c : Caller base} {s : Cpu} {i : Fin fieldStages.size}
    {k : Bool} {events : List Event} (a : Admission c s i k events) (kind : (stageAt i).operation = .freeze) :
    Crypto.Ed25519.Freeze.X86_64.Standard.Invocation (freezeBase base) := by
  let u := entered i s
  let l := leftSlot i k
  let d := destinationSlot i
  have h := validSlots i k
  have atCode : Crypto.Ed25519.Freeze.X86_64.Standard.codeRegion (freezeBase base) = Routine.area .freeze base := by
    change (⟨freezeBase base, _⟩ : Region) = ⟨freezeBase base, byteLength (Routine.image .freeze)⟩
    congr 1
  have link : Crypto.Ed25519.Freeze.X86_64.Standard.stackRegion u = workSlice c 232 8 := a.link
  have left : fieldRegion (Crypto.Ed25519.Freeze.X86_64.inputAddr u) = l.area c :=
    (congrArg fieldRegion a.left).trans (l.field c)
  have result : fieldRegion (Crypto.Ed25519.Freeze.X86_64.resultAddr u) = d.area c :=
    (congrArg fieldRegion (a.destFreeze kind)).trans (d.field c)
  refine {
    cpu := u
    authority := c.clipped
    pc := a.landing (r := .freeze) (congrArg FieldOperation.routine kind)
    code := a.code .freeze
    live := a.dispatch.live
    stackAligned := a.stackAligned
    resultAligned := congrArg (fun region : Region => region.base.toNat % 8) result |>.trans
      (d.aligned c h.2.2.1)
    inputAligned := congrArg (fun region : Region => region.base.toNat % 8) left |>.trans
      (l.aligned c h.1)
    returnCanonical := a.returnCanonical
    codeExtent := atCode.symm ▸ Routine.valid .freeze c.linkedValid
    linkExtent := link.symm ▸ slice_valid c.storageValid (by decide : 232 + 8 ≤ 648) (by decide)
    resultExtent := result.symm ▸ d.extent c h.2.2.1
    inputExtent := left.symm ▸ l.extent c h.1
    separatesInput := by
      rw [result, left]
      exact Slot.apart c h.2.2.1 h.1 h.2.2.2.2.2.1 h.2.2.2.1 (Ne.symm h.2.2.2.2.2.2.1)
    separatesCode := by rw [result, atCode]; exact Slot.codeApart c h.2.2.1 h.2.2.2.2.2.1 .freeze
    separatesLink := by
      rw [result, link]
      exact fun p found => Slot.workApart c h.2.2.1 (by decide : 232 + 8 ≤ 240) (by decide) p found.symm
    codeAccess := atCode.symm ▸ c.codeAccess .freeze
    linkAccess := link.symm ▸ c.workRead (by decide : 232 + 8 ≤ 648) (by decide)
    inputAccess := left.symm ▸ l.readGrant c h.1 h.2.2.2.1
    writable := result.symm ▸ d.writeGrant c h.2.2.1 h.2.2.2.2.2.1 }

end Crypto.Ed25519.PointDecode.X86_64
