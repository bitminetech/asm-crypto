import Proofs.Ed25519PointMul.X86Children

namespace Crypto.Ed25519.PointMul.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.Ed25519.PointEncode (PointBytes WellFormed fields)
open Crypto.Ed25519.PointAdd.X86_64 (pointAt)
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_valid)
open Crypto.HMACSHA256.X86_64 (store64_outside)
open Crypto.X86_64 (Event savedReg)

set_option maxRecDepth 8192
set_option maxHeartbeats 2800000

theorem pointAt_congr {s t : Cpu} {region : Region} (valid : region.Valid) (size : region.bytes = 128)
    (mem : ∀ p, region.Contains p → s.mem.read p = t.mem.read p) :
    pointAt s region.base = pointAt t region.base := by
  apply Vector.ext
  intro i hi
  simp only [pointAt, Vector.getElem_ofFn]
  exact congrArg UInt8.ofBitVec (mem _ (caller_region_contains_offset _ valid i (by omega)))
where
  caller_region_contains_offset := Crypto.ARM64.Imported.caller_region_contains_offset

theorem Dispatch.keeps {base : Val} {c : Call base} {ch : Child} {s t : Cpu} {events}
    (d : Dispatch base ch c.borrowed s t events) (sp : s.regs.get .rsp = c.cpu.regs.get .rsp - 440#64)
    (p : Val) (outside : ¬(returnSlot c.cpu).Contains p) :
    t.mem.read p = s.mem.read p := by
  have addr : s.regs.get .rsp - 8#64 = (returnSlot c.cpu).base := by
    rw [sp]
    unfold returnSlot slice stackRegion
    bv_omega
  have valid : (returnSlot c.cpu).Valid := slice_valid c.stackValid (by change 720 ≤ 1160; decide) (by decide)
  rw [d.memory, addr]
  exact store64_outside _ _ _ _ (caller_outside_delta _ valid p outside)

set_option maxHeartbeats 2400000 in
theorem Dispatch.saved {base : Val} {auth : Authority} {ch : Child} {s t : Cpu} {events}
    (d : Dispatch base ch auth s t events) (i : Fin 6) :
    t.regs.get (savedReg i) = s.regs.get (savedReg i) := by
  cases ch <;> fin_cases i <;> rw [d.regs] <;> rfl

def Child.budget : Child → Nat
  | .double => 1498
  | .add => 1772

def Child.compute (ch : Child) (left right : Crypto.Ed25519.PublicKey.ExtendedPoint) :
    Crypto.Ed25519.PublicKey.ExtendedPoint :=
  match ch with
      | .double => Crypto.Ed25519.PublicKey.double left
      | .add => Crypto.Ed25519.PublicKey.add left
        right

structure ChildResult {base : Val} (c : Call base) (ch : Child) (s t : Cpu) : Prop where
  live : t.ms = none
  pc : t.rip = ch.continuation base
  stack : t.regs.get .rsp = c.cpu.regs.get .rsp - 440#64
  saved : ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i)
  valid : WellFormed (pointAt t (ch.output c.cpu).base)
  coordinates : (fields (pointAt t (ch.output c.cpu).base)).point =
    ch.compute (fields (pointAt s (ch.input c.cpu).base)).point (fields (pointAt s (snapshot c.cpu).base)).point
  frame : ∀ p, ¬(ch.scratch c.cpu).Contains p → ¬(ch.output c.cpu).Contains p → t.mem.read p = s.mem.read p

private theorem restoredSP {base : Val} (c : Call base) {ch : Child} {u t : Cpu}
    (layout : ChildLayout c.cpu ch u) (restored : t.regs.get .rsp = u.regs.get .rsp + 8#64) :
    t.regs.get .rsp = c.cpu.regs.get .rsp - 440#64 := by
  rw [restored, layout.sp]
  unfold returnSlot slice stackRegion
  bv_omega

theorem transportDouble {base : Val} (c : Call base) {s u : Cpu} {head past : List Event}
    (dispatch : Dispatch base .double c.borrowed s u head)
    (prior : NativePath base c.borrowed c.cpu past u)
    (layout : ChildLayout c.cpu .double u)
    (valid : WellFormed (pointAt u (Child.input .double c.cpu).base))
    {out : Cpu} {events : List Event}
    (replay : PointDouble.X86_64.NativePath (doubleBase base) (doubleCall c dispatch prior layout valid).borrowed u events out)
    (result : PointDouble.X86_64.SerialResult (doubleCall c dispatch prior layout valid).toInvocation out) :
    NativePath base c.borrowed u events out ∧ ChildResult c .double u out := by
  let call := doubleCall c dispatch prior layout valid
  have ran := NativePath.ofDouble replay
  have inputAt : PointDouble.X86_64.input u = pointAt u (Child.input .double c.cpu).base := by
    unfold PointDouble.X86_64.input
    rw [layout.doubleIn]
    rfl
  have outputAt : PointDouble.X86_64.output u out = pointAt out (Child.output .double c.cpu).base := by
    unfold PointDouble.X86_64.output
    rw [layout.doubleOut]
    rfl
  have sameIn : PointDouble.X86_64.input call.toInvocation.cpu = PointDouble.X86_64.input u := rfl
  have sameOut : PointDouble.X86_64.output call.toInvocation.cpu out = PointDouble.X86_64.output u out := rfl
  refine ⟨ran.widen (fun _ h => h.1) (fun _ h => h.1) (fun _ h => h.1),
    ⟨result.running, result.link.trans dispatch.returnWord, restoredSP c layout result.stack,
      result.saved, ?_, ?_, ?_⟩⟩
  · rw [← outputAt, ← sameOut]
    exact result.valid
  · have equality := result.coordinates
    change (fields (PointDouble.X86_64.output u out)).point =
      Crypto.Ed25519.PublicKey.double (fields (PointDouble.X86_64.input u)).point at equality
    rw [inputAt, outputAt] at equality
    exact equality
  · intro p notScratch notOutput
    apply ran.keepsNonWritable
    rintro ⟨_, h | h⟩
    · exact notScratch (layout.doubleScratch ▸ h)
    · exact notOutput (layout.doubleOut ▸ h)

theorem doubleReplay {base : Val} (c : Call base) {s u : Cpu} {head past : List Event}
    (dispatch : Dispatch base .double c.borrowed s u head)
    (prior : NativePath base c.borrowed c.cpu past u)
    (layout : ChildLayout c.cpu .double u)
    (valid : WellFormed (pointAt u (Child.input .double c.cpu).base)) :
    ∃ out events, NativePath base c.borrowed u events out ∧ events.length ≤ Child.budget .double ∧
      ChildResult c .double u out ∧
      PointDouble.X86_64.NativePath (doubleBase base) (doubleCall c dispatch prior layout valid).borrowed u events out := by
  let call := doubleCall c dispatch prior layout valid
  obtain ⟨out, events, replay, count, result⟩ := PointDouble.X86_64.serial_doubling call.toInvocation call.scoped
  have lifted := transportDouble c dispatch prior layout valid replay result
  exact ⟨out, events, lifted.1, count, lifted.2, replay⟩

theorem transportAdd {base : Val} (c : Call base) {s u : Cpu} {head past : List Event}
    (dispatch : Dispatch base .add c.borrowed s u head)
    (prior : NativePath base c.borrowed c.cpu past u)
    (layout : ChildLayout c.cpu .add u)
    (valid : WellFormed (pointAt u (Child.input .add c.cpu).base))
    (right : WellFormed (pointAt u (snapshot c.cpu).base))
    {out : Cpu} {events : List Event}
    (replay : PointAdd.X86_64.NativePath (addBase base) (addCall c dispatch prior layout valid right).borrowed u events out)
    (result : PointAdd.X86_64.SerialResult (addCall c dispatch prior layout valid right).toInvocation out) :
    NativePath base c.borrowed u events out ∧ ChildResult c .add u out := by
  let call := addCall c dispatch prior layout valid right
  have ran := NativePath.ofAdd replay
  have inputAt : PointAdd.X86_64.input call.toInvocation.cpu = pointAt u (Child.input .add c.cpu).base := by
    change PointAdd.X86_64.input u = _
    unfold PointAdd.X86_64.input
    rw [layout.addIn]
  have rightAt : PointAdd.X86_64.rightInput call.toInvocation.cpu = pointAt u (snapshot c.cpu).base := by
    change PointAdd.X86_64.rightInput u = _
    unfold PointAdd.X86_64.rightInput
    rw [layout.addRight]
  have outputAt : PointAdd.X86_64.output call.toInvocation.cpu out = pointAt out (Child.output .add c.cpu).base := by
    change PointAdd.X86_64.output u out = _
    unfold PointAdd.X86_64.output
    rw [layout.addOut]
  refine ⟨ran.widen (fun _ h => h.1) (fun _ h => h.1) (fun _ h => h.1),
    ⟨result.running, result.link.trans dispatch.returnWord, restoredSP c layout result.stack,
      result.saved, ?_, ?_, ?_⟩⟩
  · rw [← outputAt]
    exact result.valid
  · have equality := result.coordinates
    change (fields (PointAdd.X86_64.output call.toInvocation.cpu out)).point =
      Crypto.Ed25519.PublicKey.add (fields (PointAdd.X86_64.input call.toInvocation.cpu)).point
        (fields (PointAdd.X86_64.rightInput call.toInvocation.cpu)).point at equality
    rw [inputAt, rightAt, outputAt] at equality
    exact equality
  · intro p notScratch notOutput
    apply ran.keepsNonWritable
    rintro ⟨_, h | h⟩
    · exact notScratch (layout.addScratch ▸ h)
    · exact notOutput (layout.addOut ▸ h)

theorem addReplay {base : Val} (c : Call base) {s u : Cpu} {head past : List Event}
    (dispatch : Dispatch base .add c.borrowed s u head)
    (prior : NativePath base c.borrowed c.cpu past u)
    (layout : ChildLayout c.cpu .add u)
    (valid : WellFormed (pointAt u (Child.input .add c.cpu).base))
    (right : WellFormed (pointAt u (snapshot c.cpu).base)) :
    ∃ out events, NativePath base c.borrowed u events out ∧ events.length ≤ Child.budget .add ∧
      ChildResult c .add u out ∧
      PointAdd.X86_64.NativePath (addBase base) (addCall c dispatch prior layout valid right).borrowed u events out := by
  let call := addCall c dispatch prior layout valid right
  obtain ⟨out, events, replay, count, result⟩ := PointAdd.X86_64.serial_addition call.toInvocation call.scoped
  have lifted := transportAdd c dispatch prior layout valid right replay result
  exact ⟨out, events, lifted.1, count, lifted.2, replay⟩

#print axioms doubleReplay
#print axioms addReplay

end Crypto.Ed25519.PointMul.X86_64
