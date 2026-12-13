import Proofs.Ed25519Verify.ARM64AddNative

namespace Crypto.Ed25519.Verify.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Ed25519.Sign.ARM64 (Schedule)
open Crypto.Ed25519.PointAdd.ARM64 (Invocation SamePublic borrow inputRegion rightRegion outputRegion
  stackRegion wrapperRegion childRegion coefficientRegion childImage coefficientBytes shared input rightInput)
open Crypto.Ed25519.PointEncode (WellFormed)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion_valid)

def addBase (base : BitVec 64) := base + 0x970#64

structure AddImages (base : BitVec 64) (text : Region) (m : Arm64.Memory) : Prop where
  wrapper : (Crypto.Ed25519.PointAdd.ARM64.program (addBase base)).CodeLoaded m
  child : ∀ op, (childImage (addBase base) op).CodeLoaded m
  wrapperFits : (wrapperRegion (addBase base)).Valid
  childFits : ∀ op, (childRegion (addBase base) op).Valid
  coefficientFits : (coefficientRegion (addBase base)).Valid
  wrapperInside : ∀ p, (wrapperRegion (addBase base)).Contains p → text.Contains p
  childInside : ∀ op p, (childRegion (addBase base) op).Contains p → text.Contains p
  coeffInside : ∀ p, (coefficientRegion (addBase base)).Contains p → text.Contains p
  coefficient : ∀ i : Fin 32, UInt8.ofBitVec (m.read8
    ((coefficientRegion (addBase base)).base + BitVec.ofNat 64 i.val)) = coefficientBytes[i.val]!
  coeffRead : ∀ p, (coefficientRegion (addBase base)).Contains p → m.canRead p 1 = true

set_option maxRecDepth 12000 in
structure AddReady (base : BitVec 64) (scope : BorrowScope) (root entry : State) where
  call : Invocation (addBase base)
  cpu : call.cpu = entry
  own : AddOwnership (addBase base) scope call.cpu
  privateWrites : ∀ p, (borrow (addBase base) entry).exclusive p → (workArea root.sp).Contains p
  link : entry.readReg64 .lr = base + 300#64

set_option maxRecDepth 15000 in
def addReady {base scope root entry text} (q : PreludeInput base scope root text)
    (cur : RootCursor base scope root entry 2416) (images : AddImages base text entry.mem)
    (a : entry.readReg64 .x0 = entry.sp + 128#64) (b : entry.readReg64 .x1 = entry.sp + 256#64)
    (dst : entry.readReg64 .x2 = entry.sp + 384#64) (link : entry.readReg64 .lr = base + 300#64)
    (left : WellFormed (input entry)) (right : WellFormed (rightInput entry)) :
    AddReady base scope root entry := by
  have stack := cur.stack.slice 480 736 (by decide)
  have readL := cur.stack.slice 1344 128 (by decide)
  have readR := cur.stack.slice 1472 128 (by decide)
  have write := cur.stack.slice 1600 128 (by decide)
  have stackEq : regionSlice (localFrame root.sp) 480 736 = stackRegion entry :=
    childSlice cur.sp (n := 736) (by decide)
  have leftEq : regionSlice (localFrame root.sp) 1344 128 = inputRegion entry := by
    rw [rootSlice cur.sp 128 128, slot, inputRegion, a]
  have rightEq : regionSlice (localFrame root.sp) 1472 128 = rightRegion entry := by
    rw [rootSlice cur.sp 256 128, slot, rightRegion, b]
  have destEq : regionSlice (localFrame root.sp) 1600 128 = outputRegion entry := by
    rw [rootSlice cur.sp 384 128, slot, outputRegion, dst]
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
  let c : Invocation (addBase base) := {
    cpu := entry, entry := cur.pc, live := cur.live, text := images.wrapper, child := images.child,
    wrapperFits := images.wrapperFits, childFits := images.childFits, inputFits := leftEq ▸ readL.1,
    rightFits := rightEq ▸ readR.1, coefficientFits := images.coefficientFits, outputFits := destEq ▸ write.1,
    codeAligned := by
      rw [addBase, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod, q.baseAlign]
      decide
    stackFits := by
      have space := cur.stack.space
      have lower : (704#64 : BitVec 64) ≤ root.sp := by
        apply BitVec.le_def.mpr
        change 704 ≤ root.sp.toNat
        omega
      rw [cur.sp, BitVec.toNat_sub_of_le lower]
      change 736 ≤ root.sp.toNat - 704
      omega
    inputAligned := by
      rw [inputRegion, a, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod, align]
      decide
    rightAligned := by
      rw [rightRegion, b, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod, align]
      decide
    outputAligned := by
      rw [outputRegion, dst, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod, align]
      decide
    stackAligned := beq_iff_eq.mpr bits,
    returnAligned := by
      have h : base.toNat % 4 = 0 := by have := q.baseAlign; omega
      rw [link, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64), Nat.add_mod, h]
      decide
    inputValid := left, rightValid := right, coefficientLoaded := images.coefficient, coefficientRead := images.coeffRead,
    rightRead := rightEq ▸ readR.2.2.1, inputRead := leftEq ▸ readL.2.2.1, stackRead := stackEq ▸ stack.2.2.1,
    stackWrite := stackEq ▸ stack.2.2.2, outputWrite := destEq ▸ write.2.2.2,
    stackShared := by
      intro p h read
      rcases read with w | ⟨op, code⟩ | l | r | coeff
      · exact q.textApart p ⟨stackFrame p h, images.wrapperInside p w⟩
      · exact q.textApart p ⟨stackFrame p h, images.childInside op p code⟩
      · exact disjoint (by decide) (by decide) p ⟨stackEq ▸ h, leftEq ▸ l⟩
      · exact disjoint (by decide) (by decide) p ⟨stackEq ▸ h, rightEq ▸ r⟩
      · exact q.textApart p ⟨stackFrame p h, images.coeffInside p coeff⟩
    outputShared := by
      intro p h read
      rcases read with w | ⟨op, code⟩ | l | r | coeff
      · exact q.textApart p ⟨destFrame p h, images.wrapperInside p w⟩
      · exact q.textApart p ⟨destFrame p h, images.childInside op p code⟩
      · exact disjoint (by decide) (by decide) p ⟨leftEq ▸ l, destEq ▸ h⟩
      · exact disjoint (by decide) (by decide) p ⟨rightEq ▸ r, destEq ▸ h⟩
      · exact q.textApart p ⟨destFrame p h, images.coeffInside p coeff⟩
    stackOutput := fun p h => disjoint (by decide) (by decide) p ⟨stackEq ▸ h.1, destEq ▸ h.2⟩ }
  have writes (p : Address) : (borrow (addBase base) entry).exclusive p → scope.exclusive p := by
    rintro (stackHit | outHit)
    · exact q.privateStack p (stackFrame p stackHit)
    · exact q.privateStack p (destFrame p outHit)
  refine ⟨c, rfl, ⟨?_, writes⟩, ?_, link⟩
  · intro p h
    rcases h with (code | ⟨op, code⟩ | l | r | coeff) | own
    · exact q.textOwned p (images.wrapperInside p code)
    · exact q.textOwned p (images.childInside op p code)
    · exact .inr (q.privateStack p (readL.2.1 p (leftEq ▸ l)))
    · exact .inr (q.privateStack p (readR.2.1 p (rightEq ▸ r)))
    · exact q.textOwned p (images.coeffInside p coeff)
    · exact .inr (writes p own)
  · intro p h
    rcases h with (st | out)
    · exact inside (by decide) p (stackEq ▸ st)
    · exact inside (by decide) p (destEq ▸ out)

set_option maxRecDepth 12000 in
theorem AddReady.pair {base scopeL scopeR rootL rootR entryL entryR text}
    (l : AddReady base scopeL rootL entryL) (r : AddReady base scopeR rootR entryR)
    (lc : RootCursor base scopeL rootL entryL 2416) (rc : RootCursor base scopeR rootR entryR 2416)
    (q : PreludeInput base scopeL rootL text) (p : PreludeInput base scopeR rootR text)
    (agree : SamePublic l.call r.call)
    (stopL : ¬(borrow (addBase base) l.call.cpu).protected (l.call.cpu.readReg64 .lr))
    (stopR : ¬(borrow (addBase base) r.call.cpu).protected (r.call.cpu.readReg64 .lr))
    (envL : BorrowEnvironment scopeL (fun _ => True)) (envR : BorrowEnvironment scopeR (fun _ => True))
    (tickL tickR : Nat) (fpcrL fpcrR : BitVec 32) :
    ∃ a b ev, Schedule envL tickL ⟨entryL, fpcrL⟩ ev ⟨a, fpcrL⟩ ∧
      Schedule envR tickR ⟨entryR, fpcrR⟩ ev ⟨b, fpcrR⟩ ∧
      RootCursor base scopeL rootL a 300 ∧ RootCursor base scopeR rootR b 300 ∧ Added l.call a ∧ Added r.call b ∧
      (∀ p, scopeL.protected p → ¬(borrow (addBase base) entryL).exclusive p → a.mem.cells p = entryL.mem.cells p) ∧
      (∀ p, scopeR.protected p → ¬(borrow (addBase base) entryR).exclusive p → b.mem.cells p = entryR.mem.cells p) ∧
      ev.length ≤ 1695 := by
  obtain ⟨a, b, ev, lp, rp, av, bv, lf, rf, count⟩ :=
    add_scheduled_pair agree l.own r.own stopL stopR envL envR tickL tickR
  have left := l.cpu ▸ lp fpcrL
  have right := r.cpu ▸ rp fpcrR
  have finish {scope : BorrowScope} {root entry out : State} {env : BorrowEnvironment scope (fun _ => True)}
      {tick fpcr events} (ad : PreludeInput base scope root text) (cur : RootCursor base scope root entry 2416)
      (h : AddReady base scope root entry)
      (run : Schedule env tick ⟨entry, fpcr⟩ events ⟨out, fpcr⟩)
      (value : Added h.call out)
      (keep : ∀ p, scope.protected p → ¬(borrow (addBase base) entry).exclusive p →
        out.mem.cells p = entry.mem.cells p) : RootCursor base scope root out 300 := by
    exact cur.advanceNative ad run (value.pc.trans ((congrArg (·.readReg64 .lr) h.cpu).trans h.link))
      value.live (h.cpu ▸ value.abi) (fun p owned outside => keep p owned (fun w => outside (h.privateWrites p w)))
  exact ⟨a, b, ev, left, right, finish q lc l left av (l.cpu ▸ lf), finish p rc r right bv (r.cpu ▸ rf),
    av, bv, l.cpu ▸ lf, r.cpu ▸ rf, count⟩

end Crypto.Ed25519.Verify.ARM64
