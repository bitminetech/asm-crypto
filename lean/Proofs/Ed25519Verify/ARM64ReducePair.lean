import Proofs.Ed25519Verify.ARM64ChildCursor
import Proofs.Ed25519Sign.ARM64ReduceStage

namespace Crypto.Ed25519.Verify.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Ed25519.Sign.ARM64 (Schedule)
open Crypto.Ed25519.ScalarReduce (modulusWords)
open Crypto.Ed25519.ScalarReduce.ARM64 (Invocation Text Result SamePublic inputRegion outputRegion localsRegion
  scopeAt wholeEvents whole_events_public whole_event_count poolRegion)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion_valid)
open private native from Proofs.Ed25519Sign.ARM64ReduceStage

def reduceBase (base : BitVec 64) := base + 0x2e0#64

structure ReduceImages (base : BitVec 64) (scope : BorrowScope) (text : Region) (m : Arm64.Memory) : Prop where
  code : ∀ t : Text, (t.program (reduceBase base)).CodeLoaded m
  codeFit : ∀ t : Text, (t.region (reduceBase base)).Valid
  codeInside : ∀ t : Text, ∀ p, (t.region (reduceBase base)).Contains p → text.Contains p
  pool : Crypto.Ed25519.ScalarMul.ARM64.Readable (poolRegion (reduceBase base)) m
  poolInside : ∀ p, (poolRegion (reduceBase base)).Contains p → text.Contains p
  poolWords : ∀ i : Fin 17, m.read64 ((poolRegion (reduceBase base)).base + BitVec.ofNat 64 (8 * i.val)) =
    BitVec.ofNat 64 modulusWords[i.val]!

set_option maxRecDepth 12000 in
structure ReduceReady (base : BitVec 64) (scope : BorrowScope) (root entry : State) where
  invocation : Invocation (reduceBase base)
  cpu : invocation.cpu = entry
  owns : ∀ p, (scopeAt (reduceBase base) entry).protected p → scope.protected p
  writes : ∀ p, (scopeAt (reduceBase base) entry).exclusive p → scope.exclusive p
  privateWrites : ∀ p, (scopeAt (reduceBase base) entry).exclusive p → (workArea root.sp).Contains p
  link : entry.readReg64 .lr = base + 176#64

set_option maxRecDepth 13000 in
def reduceReady {base scope root entry text}
    (q : PreludeInput base scope root text) (cur : RootCursor base scope root entry 736)
    (img : ReduceImages base scope text entry.mem)
    (read : entry.readReg64 .x0 = entry.sp + 384#64)
    (write : entry.readReg64 .x1 = entry.sp + 448#64)
    (link : entry.readReg64 .lr = base + 176#64) : ReduceReady base scope root entry := by
  have loc : regionSlice (localFrame root.sp) 992 224 = localsRegion entry :=
    childSlice cur.sp (n := 224) (by decide)
  have input : regionSlice (localFrame root.sp) 1600 64 = inputRegion entry := by
    rw [rootSlice cur.sp 384 64, inputRegion, read, slot]
  have output : regionSlice (localFrame root.sp) 1664 32 = outputRegion entry := by
    rw [rootSlice cur.sp 448 32, outputRegion, write, slot]
  have localGrant := cur.stack.slice 992 224 (by decide)
  have readGrant := cur.stack.slice 1600 64 (by decide)
  have writeGrant := cur.stack.slice 1664 32 (by decide)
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
  have localInside (p : Address) (hit : (localsRegion entry).Contains p) : (localFrame root.sp).Contains p :=
    localGrant.2.1 p (loc ▸ hit)
  have outputInside (p : Address) (hit : (outputRegion entry).Contains p) : (localFrame root.sp).Contains p :=
    writeGrant.2.1 p (output ▸ hit)
  let actual : Invocation (reduceBase base) := {
    cpu := entry, entry := cur.pc, live := cur.live, code := img.code, codeValid := img.codeFit,
    pool := img.pool, poolWords := img.poolWords,
    input := ⟨input ▸ readGrant.1, input ▸ readGrant.2.2.1⟩, stack := ⟨loc ▸ localGrant.1, loc ▸ localGrant.2.2.1⟩,
    outputValid := output ▸ writeGrant.1, stackWrite := loc ▸ localGrant.2.2.2,
    outputWrite := output ▸ writeGrant.2.2.2,
    inputOutput := by
      rw [← input, ← output]
      exact regionSlices_disjoint _ _ _ _ _ frame (by decide) (by change _ ≤ 1920; decide)
    stackInput := by
      rw [← loc, ← input]
      exact regionSlices_disjoint _ _ _ _ _ frame (by decide) (by change _ ≤ 1920; decide)
    stackOutput := by
      rw [← loc, ← output]
      exact regionSlices_disjoint _ _ _ _ _ frame (by decide) (by change _ ≤ 1920; decide)
    stackPool := fun p h => q.textApart p ⟨localInside p h.1, img.poolInside p h.2⟩,
    outputPool := fun p h => q.textApart p ⟨outputInside p h.1, img.poolInside p h.2⟩,
    stackCode := fun t p h => q.textApart p ⟨localInside p h.1, img.codeInside t p h.2⟩,
    outputCode := fun t p h => q.textApart p ⟨outputInside p h.1, img.codeInside t p h.2⟩,
    alignedStack := beq_iff_eq.mpr stackBits,
    alignedReturn := by
      have h : base.toNat % 4 = 0 := by have := q.baseAlign; omega
      rw [link, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64), Nat.add_mod, h]
      decide
    inputAligned := by
      change (entry.readReg64 .x0).toNat % 8 = 0
      rw [read, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod, aligned]
      decide
    outputAligned := by
      change (entry.readReg64 .x1).toNat % 8 = 0
      rw [write, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod, aligned]
      decide
    poolAligned := by
      change (base + 0x2e0#64 + 4872#64).toNat % 8 = 0
      rw [BitVec.add_assoc, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod, q.baseAlign]
      decide }
  have writes (p : Address) : (scopeAt (reduceBase base) entry).exclusive p → scope.exclusive p := by
    rintro (scratch | dst)
    · exact q.privateStack p (localInside p scratch)
    · exact q.privateStack p (outputInside p dst)
  have inWork {off len : Nat} (fit : off + len ≤ 1824) (p : Address)
      (h : (regionSlice (localFrame root.sp) off len).Contains p) : (workArea root.sp).Contains p := by
    apply regionSlice_inside _ _ _ (cur.stack.slice 0 1824 (by decide)).1 fit p
    simpa [workArea, regionSlice] using h
  refine ⟨actual, rfl, ?_, writes, ?_, link⟩
  · intro p h
    rcases h with (⟨t, code⟩ | pool | ⟨source, _⟩) | own
    · exact q.textOwned p (img.codeInside t p code)
    · exact q.textOwned p (img.poolInside p pool)
    · exact .inr (q.privateStack p (readGrant.2.1 p (input ▸ source)))
    · exact .inr (writes p own)
  · intro p h
    rcases h with scratch | dst
    · exact inWork (by decide) p (loc ▸ scratch)
    · exact inWork (by decide) p (output ▸ dst)

set_option maxRecDepth 13000 in
theorem ReduceReady.pair {base scopeL scopeR rootL rootR entryL entryR text}
    (l : ReduceReady base scopeL rootL entryL) (r : ReduceReady base scopeR rootR entryR)
    (lc : RootCursor base scopeL rootL entryL 736) (rc : RootCursor base scopeR rootR entryR 736)
    (q : PreludeInput base scopeL rootL text) (p : PreludeInput base scopeR rootR text)
    (agree : SamePublic l.invocation.cpu r.invocation.cpu)
    (envL : BorrowEnvironment scopeL (fun _ => True)) (envR : BorrowEnvironment scopeR (fun _ => True))
    (tickL tickR : Nat) (fpcrL fpcrR : BitVec 32) :
    ∃ a b, Schedule envL tickL ⟨entryL, fpcrL⟩ (wholeEvents l.invocation.cpu) ⟨a, fpcrL⟩ ∧
      Schedule envR tickR ⟨entryR, fpcrR⟩ (wholeEvents l.invocation.cpu) ⟨b, fpcrR⟩ ∧
      RootCursor base scopeL rootL a 176 ∧ RootCursor base scopeR rootR b 176 ∧
      Result l.invocation a ∧ Result r.invocation b ∧
      (∀ p, scopeL.protected p → ¬(scopeAt (reduceBase base) entryL).exclusive p → a.mem.cells p = entryL.mem.cells p) ∧
      (∀ p, scopeR.protected p → ¬(scopeAt (reduceBase base) entryR).exclusive p → b.mem.cells p = entryR.mem.cells p) := by
  obtain ⟨a, lp, lv, lf, la⟩ := native l.invocation (l.cpu.symm ▸ l.owns) (l.cpu.symm ▸ l.writes) envL tickL
  obtain ⟨b, rp, rv, rf, ra⟩ := native r.invocation (r.cpu.symm ▸ r.owns) (r.cpu.symm ▸ r.writes) envR tickR
  have left : Schedule envL tickL ⟨entryL, fpcrL⟩ (wholeEvents l.invocation.cpu) ⟨a, fpcrL⟩ := by
    have run := Schedule.ofLocal lp la fpcrL
    generalize e : wholeEvents l.invocation.cpu = events at run ⊢
    exact l.cpu ▸ run
  have right : Schedule envR tickR ⟨entryR, fpcrR⟩ (wholeEvents l.invocation.cpu) ⟨b, fpcrR⟩ := by
    have run := Schedule.ofLocal rp ra fpcrR
    rw [← whole_events_public l.invocation r.invocation agree] at run
    exact r.cpu ▸ run
  have finish {scope : BorrowScope} {root entry out : State} {env : BorrowEnvironment scope (fun _ => True)}
      {tick fpcr events} (ad : PreludeInput base scope root text) (cur : RootCursor base scope root entry 736)
      (h : ReduceReady base scope root entry)
      (run : Schedule env tick ⟨entry, fpcr⟩ events ⟨out, fpcr⟩)
      (value : Result h.invocation out)
      (keep : ∀ p, scope.protected p → ¬(scopeAt (reduceBase base) entry).exclusive p →
        out.mem.cells p = entry.mem.cells p) : RootCursor base scope root out 176 := by
    have preserved (i : Fin 13) : nonvolatile out i = nonvolatile entry i := h.cpu ▸ congrFun value.abi.nonvolatile i
    exact cur.advance ad run (value.pc.trans ((congrArg (·.readReg64 .lr) h.cpu).trans h.link))
      value.live (h.cpu ▸ value.abi.stack) ⟨preserved 1, preserved 2, preserved 3, preserved 4⟩
      ⟨preserved 0, h.cpu ▸ value.abi.vectors, h.cpu ▸ value.abi.fpsr, h.cpu ▸ value.abi.threadPointer⟩
      (fun p held outside => keep p held (fun hit => outside (h.privateWrites p hit)))
  have fL : ∀ p, scopeL.protected p → ¬(scopeAt (reduceBase base) entryL).exclusive p →
      a.mem.cells p = entryL.mem.cells p := l.cpu ▸ lf
  have fR : ∀ p, scopeR.protected p → ¬(scopeAt (reduceBase base) entryR).exclusive p →
      b.mem.cells p = entryR.mem.cells p := r.cpu ▸ rf
  exact ⟨a, b, left, right, finish q lc l left lv fL, finish p rc r right rv fR, lv, rv, fL, fR⟩

end Crypto.Ed25519.Verify.ARM64
