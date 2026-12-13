import Proofs.Ed25519Verify.ARM64Prelude
import Proofs.Ed25519PointDecode.ARM64Platform

namespace Crypto.Ed25519.Verify.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Imported hiding callerOutput
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion_valid stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (savedRegister read64_eq_of_cells)
open Crypto.Ed25519.Sign.ARM64 (Schedule)
open Crypto.Ed25519.PointDecode.ARM64 hiding program savedArea
open Crypto.Ed25519.FePow.ARM64 (fieldAt)
open Crypto.Ed25519.PointEncode (Encoding)
open Crypto.Ed25519.PointDecode (decodeCalls)
open Crypto.Poly1305.ARM64 (NativeABIFields)

attribute [local irreducible] decodeCalls rawEncoding
abbrev DecodeResult := Option (Encoding × Encoding × Encoding × Encoding)

structure KeyReturn (base : BitVec 64) (scope : BorrowScope) (s t : State)
    (result : DecodeResult) : Prop where
  cursor : RootCursor base scope s t 60
  status : t.readReg64 .x0 = if result.isSome then 0#64 else 5#64
  key : ∀ x y z w, result = some (x, y, z, w) →
    fieldAt t t.sp = x ∧ fieldAt t (t.sp + 32#64) = y ∧
      fieldAt t (t.sp + 64#64) = z ∧ fieldAt t (t.sp + 96#64) = w
  unchangedFlag : ∀ p, (⟨s.readReg64 .x3, 8⟩ : Region).Contains p → scope.protected p →
    ¬(localFrame s.sp).Contains p → t.mem.cells p = s.mem.cells p

private theorem PreparedDecode.cursor {base : BitVec 64} {scope : BorrowScope} {s : State} {text : Region}
    {q : PreludeInput base scope s text} {source target : FramedCPU}
    {env : BorrowEnvironment scope (fun _ => True)} {tick : Nat} {events} {result : DecodeResult}
    (ready : PreparedDecode q source.cpu)
    (done : ScheduledDecode (base + 0xde0#64) scope env tick source target events result) :
    KeyReturn base scope s target.cpu result := by
  have nativeSchedule : Schedule env tick ⟨source.cpu, source.fpcr⟩ events ⟨target.cpu, target.fpcr⟩ := by
    cases source with | mk state fpcr =>
    cases target with | mk out newFpcr =>
    have same : newFpcr = fpcr := done.fpcr
    subst newFpcr
    exact Schedule.ofLocal done.native done.owned fpcr
  have inside := q.stack.slice 0 1824 (by decide)
  have full := stackRegion_valid s.sp 1920 q.stack.space
  have storageEq : regionSlice (localFrame s.sp) 512 704 = storageArea source.cpu :=
    childSlice ready.depth (n := 704) (by decide)
  have resultEq : regionSlice (localFrame s.sp) 1216 128 = callerOutput source.cpu := by
    rw [callerOutput, ready.resultSlot]
    simpa [slot] using rootSlice ready.depth 0 128
  have storageWork (p : BitVec 64) (hit : (storageArea source.cpu).Contains p) :
      (workArea s.sp).Contains p := by
    have valid := inside.1
    apply regionSlice_inside (workArea s.sp) 512 704 valid (by decide : 512 + 704 ≤ 1824) p
    rw [← storageEq] at hit
    simpa only [workArea, regionSlice, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using hit
  have resultWork (p : BitVec 64) (hit : (callerOutput source.cpu).Contains p) :
      (workArea s.sp).Contains p := by
    apply regionSlice_inside (workArea s.sp) 1216 128 inside.1 (by decide : 1216 + 128 ≤ 1824) p
    rw [← resultEq] at hit
    simpa only [workArea, regionSlice, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using hit
  have kept (p : BitVec 64) (owned : scope.protected p) (other : ¬(workArea s.sp).Contains p) :
      target.cpu.mem.cells p = source.cpu.mem.cells p :=
    done.keeps p owned (fun hit => other (storageWork p hit)) (.inr (fun hit => other (resultWork p hit)))
  have sps : target.cpu.sp = s.sp - 704#64 := done.sp.trans ready.depth
  have saving : ∀ i : Fin 12, target.cpu.mem.read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
      s.readReg64 (savedRegister i.val) := by
    intro i
    refine (read64_eq_of_cells _ ?_).trans (ready.saves i)
    intro j
    have tail : savedArea s.sp = (⟨s.sp - 96#64, 96⟩ : Region) := stackRegion_slice s.sp 1920 1824 96 (by decide)
    have rawValid : (⟨s.sp - 96#64, 96⟩ : Region).Valid := by
      rw [← tail]
      exact (q.stack.slice 1824 96 (by decide)).1
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have p : (savedArea s.sp).Contains (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val + j.val)) := by
      rw [tail]
      exact caller_region_contains_offset _ rawValid _ (by change 8 * i.val + j.val < 96; have := i.isLt; have := j.isLt; omega)
    have held := (q.stack.slice 1824 96 (by decide)).2.1 _ p
    exact kept _ (.inr (q.privateStack _ held)) (fun hit =>
      regionSlices_disjoint (localFrame s.sp) 0 1824 1824 96 full (by decide) (by change 1824 + 96 ≤ 1920; decide) _ ⟨hit, p⟩)
  have platform := scheduledPlatform done.native
  have registers : target.cpu.readReg64 .x19 = s.readReg64 .x0 ∧
      target.cpu.readReg64 .x20 = s.readReg64 .x1 ∧ target.cpu.readReg64 .x21 = s.readReg64 .x2 ∧
        target.cpu.readReg64 .x22 = s.readReg64 .x3 :=
    ⟨(done.restored 2).trans ready.registers.1, (done.restored 3).trans ready.registers.2.1,
      (done.restored 4).trans ready.registers.2.2.1, (done.restored 5).trans ready.registers.2.2.2⟩
  refine ⟨⟨done.pc.trans ready.returnTo, done.live, sps, registers,
    (congrArg (fun x => x.2.2.2) platform).trans ready.platform.platform,
    (congrArg Prod.fst platform).trans ready.platform.vectors,
    (congrArg (fun x => x.2.1) platform).trans ready.platform.fpsr,
    (congrArg (fun x => x.2.2.1) platform).trans ready.platform.tls,
    Schedule_keepsVerifierStack nativeSchedule q.privateStack ready.stack,
    fun p owned work saves => (kept p owned work).trans (ready.cells p owned saves), saving⟩,
    done.status, ?_, ?_⟩
  · intro x y z w found
    simpa only [ready.resultSlot, done.sp] using done.point x y z w found
  · intro p _ owned apart
    exact (kept p owned (fun hit => apart (inside.2.1 p hit))).trans
      (ready.cells p owned (fun hit => apart ((q.stack.slice 1824 96 (by decide)).2.1 p hit)))

def preludeTrace (base root : BitVec 64) : List InstructionObservation :=
  entryTrace base root ++ dispatchTrace .decode base (root - 704#64)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4500000 in
theorem decode_pair {base : BitVec 64} {scopeL scopeR : BorrowScope} {s t : State} {text : Region}
    (q : PreludeInput base scopeL s text) (r : PreludeInput base scopeR t text)
    (sp : s.sp = t.sp) (key : s.readReg64 .x0 = t.readReg64 .x0)
    (publicBytes : rawEncoding s = rawEncoding t)
    (envL : BorrowEnvironment scopeL (fun _ => True)) (envR : BorrowEnvironment scopeR (fun _ => True))
    (tickL tickR : Nat) (fpcrL fpcrR : BitVec 32) :
    ∃ outL outR events, Schedule envL tickL ⟨s, fpcrL⟩ events ⟨outL, fpcrL⟩ ∧
      Schedule envR tickR ⟨t, fpcrR⟩ events ⟨outR, fpcrR⟩ ∧
      KeyReturn base scopeL s outL (decodeCalls (rawEncoding s)) ∧
      KeyReturn base scopeR t outR (decodeCalls (rawEncoding t)) ∧
      events.length ≤ (preludeTrace base s.sp).length + Crypto.Ed25519.PointDecode.ARM64.instructionBound := by
  obtain ⟨a, startL, readyL⟩ := prelude_scheduled q envL tickL
  obtain ⟨b, startR, readyR⟩ := prelude_scheduled r envR tickR
  have stack : a.sp = b.sp := readyL.depth.trans ((congrArg (· - 704#64) sp).trans readyR.depth.symm)
  have source : a.readReg64 .x0 = b.readReg64 .x0 := readyL.key.trans (key.trans readyR.key.symm)
  have dst : a.readReg64 .x1 = b.readReg64 .x1 := readyL.resultSlot.trans (stack.trans readyR.resultSlot.symm)
  have link := readyL.returnTo.trans readyR.returnTo.symm
  have bytes := readyL.raw.trans (publicBytes.trans readyR.raw.symm)
  obtain ⟨l, r, events, decodedL, decodedR⟩ :=
    CallerGeometry.pairedPublic (s := ⟨a, fpcrL⟩) (t := ⟨b, fpcrR⟩)
      readyL.geometry readyR.geometry readyL.owned readyR.owned readyL.start readyR.start
      readyL.running readyR.running stack source dst link bytes envL envR
      (tickL + (preludeTrace base s.sp).length) (tickR + (preludeTrace base t.sp).length)
  refine ⟨l.cpu, r.cpu, preludeTrace base s.sp ++ events, ?_, ?_, ?_, ?_, ?_⟩
  · exact (startL fpcrL).append (Schedule.ofLocal decodedL.native decodedL.owned fpcrL)
  · have seq := (startR fpcrR).append (Schedule.ofLocal decodedR.native decodedR.owned fpcrR)
    simpa only [sp, preludeTrace] using seq
  · simpa only [readyL.raw] using readyL.cursor decodedL
  · simpa only [readyR.raw] using readyR.cursor decodedR
  · rw [List.length_append]
    exact Nat.add_le_add_left decodedL.count _

end Crypto.Ed25519.Verify.ARM64
