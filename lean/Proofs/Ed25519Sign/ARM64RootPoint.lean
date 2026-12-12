import Proofs.Ed25519Sign.ARM64RootMemory
import Proofs.Ed25519Sign.ReferenceBridge

namespace Crypto.Ed25519.Sign.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Reference.SHA512Block (Word)
open Crypto.Reference.Ed25519SignRFC (encodeMultiple)
open Crypto.Ed25519.ScalarReduce.ARM64 (blockAt blockAt_words)
open Crypto.Ed25519.FePow.ARM64 (fieldAt)
open EthLib.Base.ByteOrder (toLE toLE_ofLE)
open Crypto.Ed25519.PointAdd
open Crypto.Poly1305.ARM64 (NativeABIFields)
open Crypto.Ed25519.PointEncode.ARM64 (platformCompose)

def encodeSlot : Multiply.Slot → Encode.Slot
  | .publicKey => .publicKey
  | .nonce => .nonce

def afterPoint : Multiply.Slot → Nat
  | .publicKey => stageStart .nonceHash
  | .nonce => stageStart .challengeHash

def pointWrites (slot : Multiply.Slot) (root p : Word) : Prop :=
  Multiply.writes root p ∨ Encode.writes (encodeSlot slot) root p

private theorem multiplyWithin {root p : Word} (fits : 1792 ≤ root.toNat)
    (hit : Multiply.writes root p) : (workArea root).Contains p :=
  hit.elim (workContains fits 0 1216 (by decide)) (workContains fits (1216 + 352) 128 (by decide))

private theorem encodeWithin (slot : Encode.Slot) {root p : Word} (fits : 1792 ≤ root.toNat)
    (hit : Encode.writes slot root p) : (workArea root).Contains p :=
  hit.elim (workContains fits 768 448 (by decide))
    (workContains fits (1216 + slot.output) 32 (by cases slot <;> decide))

private theorem multiplyCursor {profile base scope initial s mid slot}
    (c : RootInput profile base scope initial)
    (q : RootCursor base scope initial s (stageStart (Multiply.Slot.stage slot)))
    {env : BorrowEnvironment scope (fun _ => True)} {tick events fpcr}
    (path : Schedule env tick ⟨s, fpcr⟩ events ⟨mid, fpcr⟩)
    {a : Crypto.Ed25519.PointMul.ARM64.Invocation (base + 2272#64)}
    (view : CPUProjection a.cpu = CPUProjection (childEntry slot.stage s))
    (result : Crypto.Ed25519.PointMul.ARM64.ActualResult a mid)
    (pc : mid.pc = base + BitVec.ofNat 64 (stageSite slot.stage + 4))
    (frame : ∀ p, scope.protected p → ¬Multiply.writes initial.sp p → mid.mem.cells p = s.mem.cells p) :
    RootCursor base scope initial mid (stageStart (encodeSlot slot).stage) ∧
      mid.sp = s.sp ∧ NativeABIFields s mid := by
  have stack := result.returns.stack.trans (Multiply.setup slot base s a.cpu q.pc view).2.1
  have saved := SavedArgs.through (by cases slot <;> decide : slot.stage ≠ .expand) q.args view result.abi
  have pc' : mid.pc = base + BitVec.ofNat 64 (stageStart (encodeSlot slot).stage) := by
    cases slot <;> exact pc
  exact ⟨q.advance c pc' result.returns.live stack saved
    (path.keepsStack initial.sp (fun p h => .inr (c.owned.stack p h)) q.stack)
    (fun p owned outside => frame p owned (fun h => outside (multiplyWithin q.stack.space h))),
    stack, platformThrough view result.abi⟩

private theorem encodeCursor {profile base scope initial mid out slot}
    (c : RootInput profile base scope initial)
    (q : RootCursor base scope initial mid (stageStart (encodeSlot slot).stage))
    {env : BorrowEnvironment scope (fun _ => True)} {tick events fpcr}
    (path : Schedule env tick ⟨mid, fpcr⟩ events ⟨out, fpcr⟩)
    {a : Crypto.Ed25519.PointEncode.ARM64.Invocation (Encode.childBase base)}
    (view : CPUProjection a.cpu = CPUProjection (childEntry (encodeSlot slot).stage mid))
    (result : Crypto.Ed25519.PointEncode.ARM64.ReferenceResult a out)
    (pc : out.pc = base + BitVec.ofNat 64 (stageSite (encodeSlot slot).stage + 4))
    (frame : ∀ p, scope.protected p → ¬Encode.writes (encodeSlot slot) initial.sp p → out.mem.cells p = mid.mem.cells p) :
    RootCursor base scope initial out (afterPoint slot) ∧ out.sp = mid.sp ∧ NativeABIFields mid out := by
  have stack := result.sp.trans (Encode.setup (encodeSlot slot) base mid a.cpu q.pc view).2.1
  have saved := SavedArgs.through (by cases slot <;> decide : (encodeSlot slot).stage ≠ .expand)
    q.args view result.abi
  have pc' : out.pc = base + BitVec.ofNat 64 (afterPoint slot) := by cases slot <;> exact pc
  exact ⟨q.advance c pc' result.live stack saved
    (path.keepsStack initial.sp (fun p h => .inr (c.owned.stack p h)) q.stack)
    (fun p owned outside => frame p owned (fun h => outside (encodeWithin _ q.stack.space h))),
    stack, platformThrough view result.abi⟩

private theorem fieldBytes (s : State) (p : Word) : fieldAt s p = blockAt s.mem p := by
  unfold fieldAt
  rw [blockAt_words, ← toLE_ofLE (Crypto.X25519.Add.ARM64.readWords s.mem p).bytes,
    Crypto.X25519.Add.ofLE_words]
  rfl

structure PointResult {base : Word} {scope : BorrowScope} {initial s out : State} (slot : Multiply.Slot) : Prop where
  cursor : RootCursor base scope initial out (afterPoint slot)
  stack : out.sp = s.sp
  platform : NativeABIFields s out
  value : blockAt out.mem (out.sp + BitVec.ofNat 64 (encodeSlot slot).output) =
    encodeMultiple (blockAt s.mem (s.sp + BitVec.ofNat 64 slot.scalar))
  frame : ∀ p, scope.protected p → ¬pointWrites slot initial.sp p → out.mem.cells p = s.mem.cells p

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
theorem point_pair {profile base slot scopeL scopeR initialL initialR s t}
    (left : RootInput profile base scopeL initialL) (right : RootInput profile base scopeR initialR)
    (qL : RootCursor base scopeL initialL s (stageStart (Multiply.Slot.stage slot)))
    (qR : RootCursor base scopeR initialR t (stageStart (Multiply.Slot.stage slot)))
    (stack : s.sp = t.sp)
    (envL : BorrowEnvironment scopeL (fun _ => True)) (envR : BorrowEnvironment scopeR (fun _ => True))
    (tick : Nat) :
    ∃ outL outR events,
      (∀ fpcr, Schedule envL tick ⟨s, fpcr⟩ events ⟨outL, fpcr⟩) ∧
      (∀ fpcr, Schedule envR tick ⟨t, fpcr⟩ events ⟨outR, fpcr⟩) ∧
      events.length ≤ 847705 + (Crypto.Ed25519.PointEncode.ARM64.instructionBound + 3) ∧
      PointResult (base := base) (scope := scopeL) (initial := initialL) (s := s) (out := outL) slot ∧
      PointResult (base := base) (scope := scopeR) (initial := initialR) (s := t) (out := outR) slot := by
  obtain ⟨midL, midR, multiply, aL, aR, runML, runMR, boundM, _, _, _, _, pcML, pcMR,
    mulL, mulR, frameML, frameMR, viewML, viewMR, pointL, pointR⟩ :=
    Multiply.stage_pair (RootCursor.multiplyInput left qL) (RootCursor.multiplyInput right qR) stack envL envR tick
  obtain ⟨rL, spL, platformML⟩ := multiplyCursor left qL (runML 0) viewML mulL pcML frameML
  obtain ⟨rR, spR, platformMR⟩ := multiplyCursor right qR (runMR 0) viewMR mulR pcMR frameMR
  have formedL : Crypto.Ed25519.PointEncode.WellFormed (ARM64.pointAt midL (midL.sp + 352#64)) :=
    spL.symm ▸ pointL.1
  have formedR : Crypto.Ed25519.PointEncode.WellFormed (ARM64.pointAt midR (midR.sp + 352#64)) :=
    spR.symm ▸ pointR.1
  obtain ⟨outL, outR, encode, bL, bR, runEL, runER, boundE, inputL, inputR, destL, destR,
    pcEL, pcER, encL, encR, frameEL, frameER, viewEL, viewER⟩ :=
    Encode.stage_pair (RootCursor.encodeInput left rL formedL) (RootCursor.encodeInput right rR formedR)
      (spL.trans (stack.trans spR.symm)) envL envR (tick + multiply.length)
  obtain ⟨endL, endSpL, platformEL⟩ := encodeCursor left rL (runEL 0) viewEL encL pcEL frameEL
  obtain ⟨endR, endSpR, platformER⟩ := encodeCursor right rR (runER 0) viewER encR pcER frameER
  have valueL := encL.encoding
  have valueR := encR.encoding
  rw [fieldBytes, destL, inputL, spL, Crypto.Ed25519.Sign.point_encoding _ _ pointL] at valueL
  rw [fieldBytes, destR, inputR, spR, Crypto.Ed25519.Sign.point_encoding _ _ pointR] at valueR
  refine ⟨outL, outR, multiply ++ encode, fun fpcr => (runML fpcr).append (runEL fpcr),
    fun fpcr => (runMR fpcr).append (runER fpcr), ?_,
    ⟨endL, endSpL.trans spL, platformCompose platformML platformEL, ?_, ?_⟩,
    ⟨endR, endSpR.trans spR, platformCompose platformMR platformER, ?_, ?_⟩⟩
  · rw [List.length_append]
    omega
  · rw [endSpL, spL]
    exact valueL
  · exact fun p owned outside => (frameEL p owned (fun h => outside (.inr h))).trans
      (frameML p owned (fun h => outside (.inl h)))
  · rw [endSpR, spR]
    exact valueR
  · exact fun p owned outside => (frameER p owned (fun h => outside (.inr h))).trans
      (frameMR p owned (fun h => outside (.inl h)))

#print axioms point_pair

end Crypto.Ed25519.Sign.ARM64
