import Proofs.Ed25519Sign.ARM64RootMemory
import Proofs.Ed25519Sign.ARM64ReturnSchedule

namespace Crypto.Ed25519.Sign.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Reference.SHA512Block (Word)
open Crypto.HMACSHA256 (regionSlice_inside regionSlices_disjoint stackRegion_valid stackRegion_slice regionSlice_valid)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.Ed25519.ScalarReduce.ARM64 (blockAt blockAt_same_cells)
open Crypto.Ed25519.PublicKey.ARM64 (PublicKeyABI)
open Crypto.Poly1305.ARM64 (NativeABIFields)

structure Finishing {profile base scope initial}
    (caller : RootInput profile base scope initial) (s : State) : Prop where
  cursor : RootCursor base scope initial s (stageStart Stage.scalarAdd)
  nonceBound : (Crypto.P256.ModAdd.ARM64.readLimbs s.mem (s.sp + 256#64)).value <
    Crypto.Ed25519.ScalarAdd.order
  productBound : (Crypto.P256.ModAdd.ARM64.readLimbs s.mem (s.sp + 128#64)).value <
    Crypto.Ed25519.ScalarAdd.order
  savedWords : ∀ i : Fin 12, s.mem.read64 (s.sp + 480#64 + BitVec.ofNat 64 (8 * i.val)) =
    initial.readReg64 (savedRegister i.val)

structure Finished {profile base scope initial}
    (caller : RootInput profile base scope initial) (s out : State) : Prop where
  abi : PublicKeyABI initial out
  platform : NativeABIFields s out
  point : blockAt out.mem (initial.readReg64 .x2) = blockAt s.mem (s.sp + 64#64)
  scalar : blockAt out.mem (initial.readReg64 .x2 + 32#64) =
    Crypto.Ed25519.ScalarAdd.rfcAdd (blockAt s.mem (s.sp + 256#64)) (blockAt s.mem (s.sp + 128#64))
  frame : ∀ p, scope.protected p → ¬(localFrame initial.sp).Contains p →
    ¬(⟨initial.readReg64 .x2, 64⟩ : Region).Contains p → out.mem.cells p = initial.mem.cells p

private theorem carriedAfterAdd {profile base scope initial s mid}
    {c : RootInput profile base scope initial} (q : Finishing c s)
    {a : Crypto.Ed25519.ScalarAdd.ARM64.Standard.Invocation 136 (Scalar.addBase base)}
    (view : CPUProjection a.cpu = CPUProjection (childEntry .scalarAdd s))
    (result : Crypto.Ed25519.ScalarAdd.ARM64.Standard.Result a mid)
    (pc : mid.pc = base + 236#64) (stack : HashStack initial.sp mid.mem)
    (outputWrite : ∀ p, (⟨initial.readReg64 .x2, 64⟩ : Region).Contains p → mid.mem.canWrite p 1 = true)
    (frame : ∀ p, scope.protected p → ¬(Scalar.resultArea .add initial.sp (initial.readReg64 .x2)).Contains p →
      mid.mem.cells p = s.mem.cells p) :
    ReturnInput base initial mid scope ∧
      NativeABIFields s mid ∧
      mid.sp = s.sp ∧ mid.readReg64 .x20 = initial.readReg64 .x2 := by
  have dst := q.cursor.args.signature
  have mods := q.cursor.args.modulus
  have args := Scalar.setup .add base (initial.readReg64 .x2) s a.cpu q.cursor.pc mods dst view
  have sampled := SavedArgs.through (by decide : Stage.scalarAdd ≠ .expand) q.cursor.args view result.abi
  have sp := result.abi.stack.trans args.2.1
  have suffix : ∀ p, (Scalar.resultArea .add initial.sp (initial.readReg64 .x2)).Contains p →
      (⟨initial.readReg64 .x2, 64⟩ : Region).Contains p :=
    fun p h => regionSlice_inside _ 32 32 c.signature.valid (by decide : 32 + 32 ≤ 64) p h
  have same (p : Word) (owned : scope.protected p) (outside : ¬(⟨initial.readReg64 .x2, 64⟩ : Region).Contains p) :
      mid.mem.cells p = s.mem.cells p := frame p owned (fun h => outside (suffix p h))
  have code : (program base).CodeLoaded mid.mem := by
    apply codeLoaded_of_cells (q.cursor.rootCode c)
    intro i fit
    have size : (program base).code.length = 300 := by change (program 0#64).code.length = 300; decide +kernel
    rw [size] at fit
    exact same _ (RootCursor.textOwned c i fit) (fun hit => by
      have loc := caller_region_contains_offset (rootText base) c.textValid i fit
      exact c.signatureText _ ⟨hit, loc⟩)
  have dest : writeDestination mid = initial.readReg64 .x2 := sampled.signature
  have permissions : ∀ p, (⟨writeDestination mid, 64⟩ : Region).Contains p → mid.mem.canWrite p 1 = true :=
    fun p h => outputWrite p (dest ▸ h)
  have saved (i : Fin 12) : mid.mem.read64 (mid.sp + 480#64 + BitVec.ofNat 64 (8 * i.val)) =
      initial.readReg64 (savedRegister i.val) := by
    rw [sp]
    refine (readSized_cells_eq _ _ _ .X64 false ?_).trans (q.savedWords i)
    intro j fit
    change j < 8 at fit
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have covering := (cursorSlot q.cursor 480 96 (by decide)).2
    have valid := (cursorSlot q.cursor 480 96 (by decide)).1
    have reached := covering _ (caller_region_contains_offset _ valid (8 * i.val + j)
      (by change 8 * i.val + j < 96; have := i.isLt; omega))
    exact same _ (.inr (c.owned.stack _ reached)) (fun h => c.signature.frame _ ⟨h, reached⟩)
  have frameFields := platformThrough view result.abi
  refine ⟨⟨pc, c.live, result.status, code, RootCursor.textOwned c, stack, c.owned.stack,
    sp.trans q.cursor.sp, dest.symm ▸ c.signature.valid, ?_, ?_, permissions, saved⟩, frameFields, sp, sampled.signature⟩
  · rw [dest]
    exact fun p h => c.signature.frame p ⟨h.2, h.1⟩
  · rw [dest]
    exact c.signatureOwned

private theorem finishValue {profile base scope initial s mid out}
    {c : RootInput profile base scope initial} (q : Finishing c s)
    (abi : PublicKeyABI initial out) (platform : NativeABIFields s out)
    (sp : mid.sp = s.sp) (dst : mid.readReg64 .x20 = initial.readReg64 .x2)
    (value : blockAt mid.mem (initial.readReg64 .x2 + 32#64) =
      Crypto.Ed25519.ScalarAdd.rfcAdd (blockAt s.mem (s.sp + 256#64)) (blockAt s.mem (s.sp + 128#64)))
    (bytes : ∀ i : Fin 32, out.mem.read8 (writeDestination mid + BitVec.ofNat 64 i.val) =
      mid.mem.read8 (writeSource mid + BitVec.ofNat 64 i.val))
    (finalFrame : ∀ p, scope.protected p → ¬(⟨writeDestination mid, 32⟩ : Region).Contains p →
      out.mem.cells p = mid.mem.cells p)
    (bodyFrame : ∀ p, scope.protected p → ¬(Scalar.resultArea .add initial.sp (initial.readReg64 .x2)).Contains p →
      mid.mem.cells p = s.mem.cells p) :
    Finished c s out := by
  have outPtr : writeDestination mid = initial.readReg64 .x2 := dst
  have suffix : ∀ p, (Scalar.resultArea .add initial.sp (initial.readReg64 .x2)).Contains p →
      (⟨initial.readReg64 .x2, 64⟩ : Region).Contains p :=
    fun p h => regionSlice_inside _ 32 32 c.signature.valid (by decide : 32 + 32 ≤ 64) p h
  have nonceSlot := cursorSlot q.cursor 64 32 (by decide)
  have point : blockAt mid.mem (s.sp + 64#64) = blockAt s.mem (s.sp + 64#64) := by
    apply blockAt_same_cells
    intro i
    have byte := caller_region_contains_offset _ nonceSlot.1 i.val i.isLt
    have inside := nonceSlot.2 _ byte
    exact bodyFrame _ (.inr (c.owned.stack _ inside)) (fun h => c.signature.frame _ ⟨suffix _ h, inside⟩)
  refine ⟨abi, platform, ?_, ?_, ?_⟩
  · rw [← point, ← outPtr]
    apply Vector.ext
    intro i hi
    have h := congrArg UInt8.ofBitVec (bytes ⟨i, hi⟩)
    simpa only [blockAt, Vector.getElem_ofFn, writeSource, sp] using h
  · rw [← value]
    apply blockAt_same_cells
    intro i
    have off := caller_region_contains_offset (⟨initial.readReg64 .x2, 64⟩ : Region)
      c.signature.valid (32 + i.val) (by change 32 + i.val < 64; have := i.isLt; omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at off
    have held := c.signatureOwned _ off
    apply finalFrame _ (.inr held)
    intro hit
    rw [outPtr] at hit
    have fits : 32 + i.val < 64 := by have := i.isLt; omega
    have toNat (j : Nat) (within : j < 64) :
        (initial.readReg64 .x2 + BitVec.ofNat 64 j).toNat = (initial.readReg64 .x2).toNat + j := by
      have valid := c.signature.valid
      unfold Region.Valid at valid
      have bound : j < 2 ^ 64 := by omega
      have x : (BitVec.ofNat 64 j).toNat = j := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
      calc
        _ = (initial.readReg64 .x2).toNat + (BitVec.ofNat 64 j).toNat := by
          apply BitVec.toNat_add_of_lt
          rw [x]
          change (initial.readReg64 .x2).toNat + 64 ≤ 2 ^ 64 at valid
          omega
        _ = _ := congrArg ((initial.readReg64 .x2).toNat + ·) x
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 32 = 32#64 from rfl, ← BitVec.ofNat_add] at hit
    unfold Region.Contains at hit
    change (initial.readReg64 .x2).toNat ≤
      (initial.readReg64 .x2 + BitVec.ofNat 64 (32 + i.val)).toNat ∧
      (initial.readReg64 .x2 + BitVec.ofNat 64 (32 + i.val)).toNat < (initial.readReg64 .x2).toNat + 32 at hit
    rw [toNat _ fits] at hit
    omega
  · intro p held frameApart destApart
    have rest : ¬(⟨writeDestination mid, 32⟩ : Region).Contains p := by
      rw [outPtr]
      intro h
      apply destApart
      unfold Region.Contains at h ⊢
      simp only at h ⊢
      omega
    exact (finalFrame p held rest).trans
      ((bodyFrame p held (fun h => destApart (suffix p h))).trans (q.cursor.untouched p held frameApart))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1700000 in
theorem finish {profile base scope initial s} {c : RootInput profile base scope initial}
    (q : Finishing c s) (env : BorrowEnvironment scope (fun _ => True)) (tick : Nat) :
    ∃ out events, (∀ fpcr, Schedule env tick ⟨s, fpcr⟩ events ⟨out, fpcr⟩) ∧
      events.length ≤ 45 ∧ Finished c s out := by
  let input := q.cursor.scalarInput (slot := .add) c
  obtain ⟨mid, front, a, body, count, pc, _, _, result, frame, view, cells, _⟩ :=
    Scalar.Addition.stage input q.nonceBound q.productBound env tick
  have stack := (body 0#32).keepsStack initial.sp (fun p h => .inr (c.owned.stack p h)) q.cursor.stack
  have write (p : Word) (hit : (⟨initial.readReg64 .x2, 64⟩ : Region).Contains p) :
      mid.mem.canWrite p 1 = true :=
    ((body 0#32).keepsWrite p (.inr (c.signatureOwned p hit))).trans (input.destination.write p hit)
  obtain ⟨ret, platform, sp, dst⟩ := carriedAfterAdd q view result pc stack write frame
  obtain ⟨out, tail, abi, tailPlatform, bytes, finalFrame, _⟩ := return_scheduled ret env (tick + front.length)
  refine ⟨out, front ++ returnTrace mid.pc mid.sp (writeDestination mid) (initial.readReg64 .lr),
    fun fpcr => (body fpcr).append (tail fpcr), ?_,
    finishValue q abi (Crypto.Ed25519.PointEncode.ARM64.platformCompose platform tailPlatform)
      sp dst (Scalar.Addition.value input result view cells) bytes finalFrame frame⟩
  rw [List.length_append]
  change front.length + 16 ≤ 45
  change front.length ≤ 29 at count
  omega

#print axioms finish

private theorem finishTail {profile base scope initial s mid} {c : RootInput profile base scope initial}
    (q : Finishing c s) (env : BorrowEnvironment scope (fun _ => True)) {tick : Nat} {front}
    (body : ∀ fpcr, Schedule env tick ⟨s, fpcr⟩ front ⟨mid, fpcr⟩)
    {a : Crypto.Ed25519.ScalarAdd.ARM64.Standard.Invocation 136 (Scalar.addBase base)}
    (view : CPUProjection a.cpu = CPUProjection (childEntry .scalarAdd s))
    (cells : SameCellsOn scope.protected s.mem a.cpu.mem)
    (result : Crypto.Ed25519.ScalarAdd.ARM64.Standard.Result a mid)
    (pc : mid.pc = base + 236#64)
    (frame : ∀ p, scope.protected p → ¬(Scalar.resultArea .add initial.sp (initial.readReg64 .x2)).Contains p →
      mid.mem.cells p = s.mem.cells p) :
    ∃ out, (∀ fpcr, Schedule env (tick + front.length) ⟨mid, fpcr⟩
      (returnTrace (base + 236#64) s.sp (initial.readReg64 .x2) (initial.readReg64 .lr)) ⟨out, fpcr⟩) ∧
      Finished c s out := by
  let input := q.cursor.scalarInput (slot := .add) c
  have stack := (body 0#32).keepsStack initial.sp (fun p h => .inr (c.owned.stack p h)) q.cursor.stack
  have write (p : Word) (hit : (⟨initial.readReg64 .x2, 64⟩ : Region).Contains p) :
      mid.mem.canWrite p 1 = true :=
    ((body 0#32).keepsWrite p (.inr (c.signatureOwned p hit))).trans (input.destination.write p hit)
  obtain ⟨ret, platform, sp, dst⟩ := carriedAfterAdd q view result pc stack write frame
  obtain ⟨out, tail, abi, tailPlatform, bytes, finalFrame, _⟩ := return_scheduled ret env (tick + front.length)
  have output : writeDestination mid = initial.readReg64 .x2 := dst
  rw [pc, sp, output] at tail
  exact ⟨out, tail, finishValue q abi (Crypto.Ed25519.PointEncode.ARM64.platformCompose platform tailPlatform)
    sp dst (Scalar.Addition.value input result view cells) bytes finalFrame frame⟩

set_option maxRecDepth 10000 in
theorem finish_pair {profile base scopeL scopeR initialL initialR s t}
    {left : RootInput profile base scopeL initialL} {right : RootInput profile base scopeR initialR}
    (qL : Finishing left s) (qR : Finishing right t)
    (stack : s.sp = t.sp) (signature : initialL.readReg64 .x2 = initialR.readReg64 .x2)
    (link : initialL.readReg64 .lr = initialR.readReg64 .lr)
    (envL : BorrowEnvironment scopeL (fun _ => True)) (envR : BorrowEnvironment scopeR (fun _ => True))
    (tick : Nat) :
    ∃ outL outR events,
      (∀ fpcr, Schedule envL tick ⟨s, fpcr⟩ events ⟨outL, fpcr⟩) ∧
      (∀ fpcr, Schedule envR tick ⟨t, fpcr⟩ events ⟨outR, fpcr⟩) ∧
      events.length ≤ 45 ∧ Finished left s outL ∧ Finished right t outR := by
  obtain ⟨midL, midR, front, a, b, addL, addR, work, pcL, pcR, resultL, resultR, viewL, viewR,
    cellsL, cellsR, frameL, frameR⟩ :=
    Scalar.Addition.stage_pair (qL.cursor.scalarInput left) (qR.cursor.scalarInput right)
      stack signature qL.nonceBound qL.productBound qR.nonceBound qR.productBound envL envR tick
  obtain ⟨outL, tailL, finalL⟩ := finishTail qL envL addL viewL cellsL resultL pcL frameL
  obtain ⟨outR, tailR, finalR⟩ := finishTail qR envR addR viewR cellsR resultR pcR frameR
  refine ⟨outL, outR, front ++ returnTrace (base + 236#64) s.sp (initialL.readReg64 .x2) (initialL.readReg64 .lr),
    fun fpcr => (addL fpcr).append (tailL fpcr), ?_, ?_, finalL, finalR⟩
  · rw [stack, signature, link]
    exact fun fpcr => (addR fpcr).append (tailR fpcr)
  · rw [List.length_append]
    change front.length + 16 ≤ 45
    change front.length ≤ 29 at work
    omega

#print axioms finish_pair

end Crypto.Ed25519.Sign.ARM64
