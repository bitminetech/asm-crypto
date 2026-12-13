import Proofs.Ed25519Verify.ARM64Cursor
import Proofs.Ed25519Verify.ARM64ScheduleOffset
import Proofs.Ed25519Sign.ARM64PointEncodeNative

namespace Crypto.Ed25519.Verify.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Ed25519.Sign.ARM64 (Schedule)
open Crypto.Ed25519.PointEncode.ARM64 (Invocation SamePublic borrow inputRegion outputRegion stackRegion
  encoderRegion powerRegion multiplyRegion freezeRegion exponentRegion pointAt ReferenceResult instructionBound)
open Crypto.Ed25519.Sign.ARM64.Encode (Ownership scheduled_pair)
open EthLib.Base.ByteOrder (toLE)
open Crypto.Ed25519.PointEncode (WellFormed)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion_valid)

def encodeBase (base : BitVec 64) := base + 0xd30#64

structure EncodeImages (base : BitVec 64) (text : Region) (m : Arm64.Memory) : Prop where
  encoder : (Crypto.Ed25519.PointEncode.ARM64.image (encodeBase base)).CodeLoaded m
  power : (Crypto.Ed25519.FePow.ARM64.powerProgram (powerRegion (encodeBase base)).base).CodeLoaded m
  multiply : (Crypto.Ed25519.FeMul.ARM64.image (multiplyRegion (encodeBase base)).base).CodeLoaded m
  freeze : (Crypto.Ed25519.Freeze.ARM64.image (freezeRegion (encodeBase base)).base).CodeLoaded m
  encoderFits : (encoderRegion (encodeBase base)).Valid
  powerFits : (powerRegion (encodeBase base)).Valid
  multiplierFits : (multiplyRegion (encodeBase base)).Valid
  freezeFits : (freezeRegion (encodeBase base)).Valid
  exponentFits : (exponentRegion (encodeBase base)).Valid
  encoderInside : ∀ p, (encoderRegion (encodeBase base)).Contains p → text.Contains p
  powerInside : ∀ p, (powerRegion (encodeBase base)).Contains p → text.Contains p
  multiplyInside : ∀ p, (multiplyRegion (encodeBase base)).Contains p → text.Contains p
  freezeInside : ∀ p, (freezeRegion (encodeBase base)).Contains p → text.Contains p
  exponentInside : ∀ p, (exponentRegion (encodeBase base)).Contains p → text.Contains p
  literal : Crypto.Ed25519.FePow.ARM64.fieldAt { (default : State) with mem := m }
    (exponentRegion (encodeBase base)).base = toLE 32 (Crypto.Ed25519.PointEncode.prime - 2)
  literalRead : ∀ p, (exponentRegion (encodeBase base)).Contains p → m.canRead p 1 = true

set_option maxRecDepth 12000 in
structure EncodeReady (base : BitVec 64) (scope : BorrowScope) (root entry : State) where
  call : Invocation (encodeBase base)
  cpu : call.cpu = entry
  own : Ownership (encodeBase base) call.cpu scope
  privateWrites : ∀ p, (borrow (encodeBase base) entry).exclusive p → (workArea root.sp).Contains p
  link : entry.readReg64 .lr = base + 312#64

set_option maxRecDepth 15000 in
def encodeReady {base scope root entry text} (q : PreludeInput base scope root text)
    (cur : RootCursor base scope root entry 3376) (images : EncodeImages base text entry.mem)
    (a : entry.readReg64 .x0 = entry.sp + 384#64)
    (dst : entry.readReg64 .x1 = entry.sp) (link : entry.readReg64 .lr = base + 312#64)
    (formed : WellFormed (pointAt entry)) : EncodeReady base scope root entry := by
  have stack := cur.stack.slice 768 448 (by decide)
  have source := cur.stack.slice 1600 128 (by decide)
  have write := cur.stack.slice 1216 32 (by decide)
  have stackEq : regionSlice (localFrame root.sp) 768 448 = stackRegion entry :=
    childSlice cur.sp (n := 448) (by decide)
  have sourceEq : regionSlice (localFrame root.sp) 1600 128 = inputRegion entry := by
    rw [rootSlice cur.sp 384 128, slot, inputRegion, a]
  have destEq : regionSlice (localFrame root.sp) 1216 32 = outputRegion entry := by
    rw [rootSlice cur.sp 0 32, slot, outputRegion, dst, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  have frame := stackRegion_valid root.sp 1920 cur.stack.space
  have bits : entry.sp &&& 15#64 = 0#64 := by
    rw [cur.sp]
    exact Crypto.Ed25519.PublicKey.ARM64.subAligned _ _ (by have := cur.stack.space; omega)
      (by decide) cur.stack.aligned
  have align : entry.sp.toNat % 8 = 0 := by
    have n := congrArg BitVec.toNat bits
    rw [BitVec.toNat_and, show (15#64).toNat = 2^4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at n
    change entry.sp.toNat % 16 = 0 at n
    omega
  have stackFrame (p : Address) (h : (stackRegion entry).Contains p) := stack.2.1 p (stackEq ▸ h)
  have destFrame (p : Address) (h : (outputRegion entry).Contains p) := write.2.1 p (destEq ▸ h)
  have inside {off len : Nat} (fit : off + len ≤ 1824) (p : Address)
      (hit : (regionSlice (localFrame root.sp) off len).Contains p) : (workArea root.sp).Contains p := by
    apply regionSlice_inside _ _ _ (cur.stack.slice 0 1824 (by decide)).1 fit p
    simpa [workArea, regionSlice] using hit
  have disjoint {o n o' n' : Nat} (le : o + n ≤ o') (fits : o' + n' ≤ 1920) :=
    regionSlices_disjoint (localFrame root.sp) o n o' n' frame le fits
  have external (p : Address) (h : (encoderRegion (encodeBase base)).Contains p ∨
      (powerRegion (encodeBase base)).Contains p ∨ (multiplyRegion (encodeBase base)).Contains p ∨
      (freezeRegion (encodeBase base)).Contains p ∨ (exponentRegion (encodeBase base)).Contains p) :
      text.Contains p := by
    rcases h with h | h | h | h | h
    · exact images.encoderInside p h
    · exact images.powerInside p h
    · exact images.multiplyInside p h
    · exact images.freezeInside p h
    · exact images.exponentInside p h
  have classify (p : Address) (h : Crypto.Ed25519.PointEncode.ARM64.readFootprint (encodeBase base) entry p) :
      ((encoderRegion (encodeBase base)).Contains p ∨
      (powerRegion (encodeBase base)).Contains p ∨ (multiplyRegion (encodeBase base)).Contains p ∨
      (freezeRegion (encodeBase base)).Contains p ∨ (exponentRegion (encodeBase base)).Contains p) ∨
      (inputRegion entry).Contains p := by
    rcases h with h | h | h | h | h | h
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
    · exact .inl (.inr (.inr (.inl h)))
    · exact .inl (.inr (.inr (.inr (.inl h))))
    · exact .inl (.inr (.inr (.inr (.inr h))))
    · exact .inr h
  let c : Invocation (encodeBase base) := {
    cpu := entry, entry := cur.pc, live := cur.live, encoder := images.encoder, power := images.power,
    multiplier := images.multiply, freeze := images.freeze, encoderFits := images.encoderFits,
    powerFits := images.powerFits, multiplierFits := images.multiplierFits, freezeFits := images.freezeFits,
    exponentFits := images.exponentFits, inputFits := sourceEq ▸ source.1, outputFits := destEq ▸ write.1,
    codeAligned := by
      rw [encodeBase, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod, q.baseAlign]
      decide
    stackFits := by
      have space := cur.stack.space
      have lower : (704#64 : BitVec 64) ≤ root.sp := by
        apply BitVec.le_def.mpr
        change 704 ≤ root.sp.toNat
        omega
      rw [cur.sp, BitVec.toNat_sub_of_le lower]
      change 448 ≤ root.sp.toNat - 704
      omega
    inputAligned := by
      rw [inputRegion, a, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod, align]
      decide
    outputAligned := by simpa [outputRegion, dst] using align
    stackAligned := beq_iff_eq.mpr bits,
    returnAligned := by
      have h : base.toNat % 4 = 0 := by have := q.baseAlign; omega
      rw [link, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64), Nat.add_mod, h]
      decide
    inputValid := formed, literal := images.literal, literalRead := images.literalRead,
    inputRead := sourceEq ▸ source.2.2.1, stackRead := stackEq ▸ stack.2.2.1,
    stackWrite := stackEq ▸ stack.2.2.2, outputWrite := destEq ▸ write.2.2.2,
    stackShared := by
      intro p h read
      rcases classify p read with code | point
      · exact q.textApart p ⟨stackFrame p h, external p code⟩
      · exact disjoint (by decide) (by decide) p ⟨stackEq ▸ h, sourceEq ▸ point⟩
    outputShared := by
      intro p h read
      rcases classify p read with code | point
      · exact q.textApart p ⟨destFrame p h, external p code⟩
      · exact disjoint (by decide) (by decide) p ⟨destEq ▸ h, sourceEq ▸ point⟩
    stackOutput := fun p h => disjoint (by decide) (by decide) p ⟨stackEq ▸ h.1, destEq ▸ h.2⟩ }
  have writes (p : Address) : (borrow (encodeBase base) entry).exclusive p → scope.exclusive p := by
    rintro (stackHit | outHit)
    · exact q.privateStack p (stackFrame p stackHit)
    · exact q.privateStack p (destFrame p outHit)
  refine ⟨c, rfl, ⟨?_, writes⟩, ?_, link⟩
  · intro p h
    rcases h with h | own
    · rcases classify p h with code | point
      · exact q.textOwned p (external p code)
      · exact .inr (q.privateStack p (source.2.1 p (sourceEq ▸ point)))
    · exact .inr (writes p own)
  · intro p h
    rcases h with (st | out)
    · exact inside (by decide) p (stackEq ▸ st)
    · exact inside (by decide) p (destEq ▸ out)

set_option maxRecDepth 12000 in
theorem EncodeReady.pair {base scopeL scopeR rootL rootR entryL entryR text}
    (l : EncodeReady base scopeL rootL entryL) (r : EncodeReady base scopeR rootR entryR)
    (lc : RootCursor base scopeL rootL entryL 3376) (rc : RootCursor base scopeR rootR entryR 3376)
    (q : PreludeInput base scopeL rootL text) (p : PreludeInput base scopeR rootR text)
    (agree : SamePublic l.call r.call)
    (stopL : ¬(borrow (encodeBase base) l.call.cpu).protected (l.call.cpu.readReg64 .lr))
    (stopR : ¬(borrow (encodeBase base) r.call.cpu).protected (r.call.cpu.readReg64 .lr))
    (envL : BorrowEnvironment scopeL (fun _ => True)) (envR : BorrowEnvironment scopeR (fun _ => True))
    (tickL tickR : Nat) (fpcrL fpcrR : BitVec 32) :
    ∃ a b ev, Schedule envL tickL ⟨entryL, fpcrL⟩ ev ⟨a, fpcrL⟩ ∧
      Schedule envR tickR ⟨entryR, fpcrR⟩ ev ⟨b, fpcrR⟩ ∧
      RootCursor base scopeL rootL a 312 ∧ RootCursor base scopeR rootR b 312 ∧ ReferenceResult l.call a ∧ ReferenceResult r.call b ∧
      (∀ p, scopeL.protected p → ¬(borrow (encodeBase base) entryL).exclusive p → a.mem.cells p = entryL.mem.cells p) ∧
      (∀ p, scopeR.protected p → ¬(borrow (encodeBase base) entryR).exclusive p → b.mem.cells p = entryR.mem.cells p) ∧
      ev.length ≤ instructionBound := by
  obtain ⟨a, b, ev, lp, rp, count, av, bv, lf, rf⟩ :=
    scheduled_pair agree stopL stopR l.own r.own (shifted envL tickL) (shifted envR tickR) 0
  have left := l.cpu ▸ Schedule.unshift_zero envL tickL (lp fpcrL)
  have right := r.cpu ▸ Schedule.unshift_zero envR tickR (rp fpcrR)
  have finish {scope : BorrowScope} {root entry out : State} {env : BorrowEnvironment scope (fun _ => True)}
      {tick fpcr events} (ad : PreludeInput base scope root text) (cur : RootCursor base scope root entry 3376)
      (h : EncodeReady base scope root entry)
      (run : Schedule env tick ⟨entry, fpcr⟩ events ⟨out, fpcr⟩)
      (value : ReferenceResult h.call out)
      (keep : ∀ p, scope.protected p → ¬(borrow (encodeBase base) entry).exclusive p →
        out.mem.cells p = entry.mem.cells p) : RootCursor base scope root out 312 := by
    exact cur.advanceNative ad run (value.returns.trans ((congrArg (·.readReg64 .lr) h.cpu).trans h.link))
      value.live (h.cpu ▸ value.abi) (fun p owned outside => keep p owned (fun w => outside (h.privateWrites p w)))
  exact ⟨a, b, ev, left, right, finish q lc l left av (l.cpu ▸ lf), finish p rc r right bv (r.cpu ▸ rf),
    av, bv, l.cpu ▸ lf, r.cpu ▸ rf, count⟩

end Crypto.Ed25519.Verify.ARM64
