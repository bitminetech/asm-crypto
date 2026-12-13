import Proofs.Ed25519Verify.ARM64ChildCursor
import Proofs.Ed25519Sign.ARM64LinkedStage
import Proofs.Ed25519Sub.ARM64Ambient

namespace Crypto.Ed25519.Verify.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.Ed25519.Sign.ARM64 (Schedule childEnvironment liftCallAccess linkedKeepsCell)
open Crypto.Poly1305.ARM64 (ScheduledExecution)
open Crypto.Ed25519.Sub.ARM64.Standard (Invocation Result resultAddr leftAddr rightAddr imageRegion subScope scheduledSub)
open Crypto.X25519.Add (fieldRegion)
open Crypto.Ed25519.PointEncode.ARM64 (WritesInside operation_frame)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion_valid)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.Ed25519.Sub.ARM64 (public_trace)
abbrev subtractImage := Crypto.Ed25519.Sub.ARM64.image

def subtractBase (base : BitVec 64) := base + 0x14f0#64

inductive NegateSlot | x | t

def NegateSlot.stage : NegateSlot → Stage
  | .x => .negateX
  | .t => .negateT

def NegateSlot.source : NegateSlot → Nat
  | .x => 256
  | .t => 352


private theorem promoteSub {base : BitVec 64} {parent child : BorrowScope}
    (includes : ∀ p, child.protected p → parent.protected p)
    (writes : ∀ p, child.exclusive p → parent.exclusive p)
    (env : BorrowEnvironment parent (fun _ => True)) (tick : Nat)
    {step before events after}
    (run : ScheduledExecution (subtractImage base) (childEnvironment includes writes env tick) step before events after)
    (rights : ∀ e ∈ events, CallAccess child (observedAccessEvent e)) :
    (∀ fpcr, Schedule env (tick + step) ⟨before, fpcr⟩ events ⟨after, fpcr⟩) ∧
      ∀ p, parent.protected p → ¬child.exclusive p → after.mem.cells p = before.mem.cells p := by
  induction run with
  | nil => exact ⟨fun fpcr => .done _ _, fun _ _ _ => rfl⟩
  | @step step s out i rest allowed live fetched globals safe _ ih =>
    let ready := env.advance (tick + step) s
    have owned : CallAccess child (observedAccessEvent (instructionObservation i ready)) :=
      rights _ List.mem_cons_self
    obtain ⟨suffix, keep⟩ := ih (fun e hit => rights e (List.mem_cons_of_mem _ hit))
    refine ⟨fun fpcr => .step (.inl (.localStep allowed)) live fetched globals
      (liftCallAccess includes writes owned) safe (by simpa only [Nat.add_assoc] using suffix fpcr), ?_⟩
    intro p held outside
    have bounded : WritesInside child i ready := by
      intro a present mark j range
      exact owned.2.1 _ ⟨a, present, mark, j, range, rfl⟩
    exact (keep p held outside).trans
      ((operation_frame child i ready (.localStep allowed) bounded p outside).trans
        (env.cells (tick + step) s trivial p held).symm)

set_option maxRecDepth 12000 in
structure NegateReady (slot : NegateSlot) (base : BitVec 64) (scope : BorrowScope) (root entry : State) where
  invocation : Invocation (subtractBase base)
  cpu : invocation.cpu = entry
  owns : ∀ p, (subScope (subtractBase base) entry).protected p → scope.protected p
  writes : ∀ p, (subScope (subtractBase base) entry).exclusive p → scope.exclusive p
  privateWrites : ∀ p, (subScope (subtractBase base) entry).exclusive p → (workArea root.sp).Contains p
  link : entry.readReg64 .lr = base + BitVec.ofNat 64 (stageSite slot.stage + 4)

set_option maxRecDepth 10000 in
def negateReady {base scope root entry text slot}
    (q : PreludeInput base scope root text) (cur : RootCursor base scope root entry 5360)
    (code : (subtractImage (subtractBase base)).CodeLoaded entry.mem)
    (codeFits : (imageRegion (subtractBase base)).Valid)
    (codeInside : ∀ p, (imageRegion (subtractBase base)).Contains p → text.Contains p)
    (zero : entry.readReg64 .x0 = entry.sp + 576#64)
    (source : entry.readReg64 .x1 = entry.sp + BitVec.ofNat 64 slot.source)
    (dest : entry.readReg64 .x2 = entry.sp)
    (link : entry.readReg64 .lr = base + BitVec.ofNat 64 (stageSite slot.stage + 4)) :
    NegateReady slot base scope root entry := by
  have srcFit : 1216 + slot.source + 32 ≤ 1920 := by cases slot <;> decide
  have srcGap : 1216 + 32 ≤ 1216 + slot.source := by cases slot <;> decide
  have wd := cur.stack.slice 1216 32 (by decide)
  have wz := cur.stack.slice 1792 32 (by decide)
  have wr := cur.stack.slice (1216 + slot.source) 32 srcFit
  have dd : regionSlice (localFrame root.sp) 1216 32 = fieldRegion (resultAddr entry) := by
    rw [rootSlice cur.sp 0 32]
    simp [Crypto.Ed25519.Verify.ARM64.slot, resultAddr, dest, fieldRegion]
  have dz : regionSlice (localFrame root.sp) 1792 32 = fieldRegion (leftAddr entry) := by
    rw [rootSlice cur.sp 576 32]
    simp [Crypto.Ed25519.Verify.ARM64.slot, leftAddr, zero, fieldRegion]
  have ds : regionSlice (localFrame root.sp) (1216 + NegateSlot.source slot) 32 = fieldRegion (rightAddr entry) := by
    rw [rootSlice cur.sp slot.source 32]
    simp [Crypto.Ed25519.Verify.ARM64.slot, rightAddr, source, fieldRegion]
  have frame := stackRegion_valid root.sp 1920 cur.stack.space
  have stackBits : entry.sp &&& 15#64 = 0#64 := by
    rw [cur.sp]
    exact Crypto.Ed25519.PublicKey.ARM64.subAligned _ _ (by have := cur.stack.space; omega)
      (by decide) cur.stack.aligned
  have aligned : entry.sp.toNat % 8 = 0 := by
    have bits := congrArg BitVec.toNat stackBits
    rw [BitVec.toNat_and, show (15#64).toNat = 2^4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at bits
    change entry.sp.toNat % 16 = 0 at bits
    omega
  have destInside (p : Address) (hit : (fieldRegion (resultAddr entry)).Contains p) : (localFrame root.sp).Contains p :=
    wd.2.1 p (dd ▸ hit)
  let actual : Invocation (subtractBase base) := {
    cpu := entry, pc := cur.pc, live := cur.live, code := code, codeExtent := codeFits,
    resultExtent := dd ▸ wd.1, leftExtent := dz ▸ wz.1, rightExtent := ds ▸ wr.1,
    leftDisjoint := by
      rw [← dd, ← dz]
      exact regionSlices_disjoint _ _ _ _ _ frame (by decide) (by change _ ≤ 1920; decide)
    rightDisjoint := by
      rw [← dd, ← ds]
      exact regionSlices_disjoint _ _ _ _ _ frame srcGap (by change _ ≤ 1920; exact srcFit)
    codeDisjoint := fun p h => q.textApart p ⟨destInside p h.1, codeInside p h.2⟩,
    alignedResult := by simpa [resultAddr, dest] using aligned
    alignedLeft := by
      rw [leftAddr, zero, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod, aligned]
      decide
    alignedRight := by
      rw [rightAddr, source, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod, aligned]
      cases slot <;> decide
    alignedStack := beq_iff_eq.mpr stackBits
    alignedReturn := by
      have h : base.toNat % 4 = 0 := by have := q.baseAlign; omega
      rw [link, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64), Nat.add_mod, h]
      cases slot <;> decide
    readLeft := dz ▸ wz.2.2.1, readRight := ds ▸ wr.2.2.1, writeResult := dd ▸ wd.2.2.2 }
  have writes (p : Address) : (subScope (subtractBase base) entry).exclusive p → scope.exclusive p :=
    fun h => q.privateStack p (destInside p h)
  refine ⟨actual, rfl, ?_, writes, ?_, link⟩
  · intro p h
    rcases h with (textHit | ⟨left | right, _⟩) | own
    · exact q.textOwned p (codeInside p textHit)
    · exact .inr (q.privateStack p (wz.2.1 p (dz ▸ left)))
    · exact .inr (q.privateStack p (wr.2.1 p (ds ▸ right)))
    · exact .inr (writes p own)
  · intro p h
    apply regionSlice_inside _ 1216 32 (cur.stack.slice 0 1824 (by decide)).1 (by decide : 1216 + 32 ≤ 1824) p
    have entryHit : (regionSlice (localFrame root.sp) 1216 32).Contains p := dd ▸ h
    simpa [workArea, regionSlice] using entryHit

set_option maxRecDepth 14000 in
theorem NegateReady.pair {base scopeL scopeR rootL rootR entryL entryR text slot}
    (l : NegateReady slot base scopeL rootL entryL) (r : NegateReady slot base scopeR rootR entryR)
    (lc : RootCursor base scopeL rootL entryL 5360) (rc : RootCursor base scopeR rootR entryR 5360)
    (q : PreludeInput base scopeL rootL text) (p : PreludeInput base scopeR rootR text)
    (agree : PublicRegisters [0, 1, 2, 30] l.invocation.cpu r.invocation.cpu)
    (envL : BorrowEnvironment scopeL (fun _ => True)) (envR : BorrowEnvironment scopeR (fun _ => True))
    (tickL tickR : Nat) (fpcrL fpcrR : BitVec 32) :
    ∃ a b events, Schedule envL tickL ⟨entryL, fpcrL⟩ events ⟨a, fpcrL⟩ ∧
      Schedule envR tickR ⟨entryR, fpcrR⟩ events ⟨b, fpcrR⟩ ∧
      RootCursor base scopeL rootL a (stageSite slot.stage + 4) ∧
      RootCursor base scopeR rootR b (stageSite slot.stage + 4) ∧
      Result l.invocation a ∧ Result r.invocation b ∧
      (∀ p, scopeL.protected p → ¬(subScope (subtractBase base) entryL).exclusive p →
        a.mem.cells p = entryL.mem.cells p) ∧
      (∀ p, scopeR.protected p → ¬(subScope (subtractBase base) entryR).exclusive p →
        b.mem.cells p = entryR.mem.cells p) ∧ events.length ≤ 21 := by
  have one {scope : BorrowScope} {root entry : State}
      (env : BorrowEnvironment scope (fun _ => True)) (tick : Nat)
      (h : NegateReady slot base scope root entry) :
      ∃ out ev, Crypto.Poly1305.ARM64.Replay (subtractImage (subtractBase base)) h.invocation.cpu
        Crypto.Ed25519.Sub.ARM64.program ev (Crypto.Ed25519.Sub.ARM64.Standard.run h.invocation.cpu) ∧
        (∀ fpcr, Schedule env tick ⟨entry, fpcr⟩ ev ⟨out, fpcr⟩) ∧ ev.length ≤ 21 ∧
        Result h.invocation out ∧
        (∀ p, scope.protected p → ¬(subScope (subtractBase base) entry).exclusive p →
          out.mem.cells p = entry.mem.cells p) := by
    have owns : ∀ p, (subScope (subtractBase base) h.invocation.cpu).protected p → scope.protected p :=
      h.cpu.symm ▸ h.owns
    have writes : ∀ p, (subScope (subtractBase base) h.invocation.cpu).exclusive p → scope.exclusive p :=
      h.cpu.symm ▸ h.writes
    obtain ⟨out, ev, serial, real, bound, value, access⟩ :=
      scheduledSub h.invocation (childEnvironment owns writes env tick)
    obtain ⟨lifted, frame⟩ := promoteSub owns writes env tick real access
    exact ⟨out, ev, serial, fun fpcr => h.cpu ▸ (by simpa only [Nat.add_zero] using lifted fpcr :
      Schedule env tick ⟨h.invocation.cpu, fpcr⟩ ev ⟨out, fpcr⟩), bound, value, h.cpu ▸ frame⟩
  obtain ⟨a, ev, pa, qa, cost, va, fa⟩ := one envL tickL l
  obtain ⟨b, ev', pb, qb, _, vb, fb⟩ := one envR tickR r
  have evs : ev = ev' := public_trace pa pb agree
  have finish {scope : BorrowScope} {root entry out : State} {env : BorrowEnvironment scope (fun _ => True)}
      {tick fpcr events} (ad : PreludeInput base scope root text) (cur : RootCursor base scope root entry 5360)
      (h : NegateReady slot base scope root entry)
      (run : Schedule env tick ⟨entry, fpcr⟩ events ⟨out, fpcr⟩)
      (value : Result h.invocation out)
      (keep : ∀ p, scope.protected p → ¬(subScope (subtractBase base) entry).exclusive p →
        out.mem.cells p = entry.mem.cells p) : RootCursor base scope root out (stageSite slot.stage + 4) := by
    exact cur.advanceNative ad run (value.returns.trans ((congrArg (·.readReg64 .lr) h.cpu).trans h.link))
      value.live (h.cpu ▸ value.abi) (fun p held outside => keep p held (fun hit => outside (h.privateWrites p hit)))
  exact ⟨a, b, ev, qa fpcrL, evs.symm ▸ qb fpcrR,
    finish q lc l (qa fpcrL) va fa, finish p rc r (qb fpcrR) vb fb, va, vb, fa, fb, cost⟩

end Crypto.Ed25519.Verify.ARM64
