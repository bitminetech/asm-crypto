import Proofs.Ed25519Verify.ARM64ChildCursor
import Proofs.Ed25519Verify.ARM64EarlyPair

namespace Crypto.Ed25519.Verify.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Ed25519.Sign.ARM64 (Schedule)
open Crypto.Ed25519.PointDecode.ARM64 (rawEncoding)
open Crypto.Ed25519.PointDecode (decodeCalls)
open Crypto.Ed25519.FePow.ARM64 (fieldAt)
open EthLib.Base.ByteOrder (ofLE)

structure PairedContext (base : BitVec 64) (text : Region) (scopeL scopeR : BorrowScope) (rootL rootR : State) where
  left : PreludeInput base scopeL rootL text
  right : PreludeInput base scopeR rootR text
  agreement : EntryPublic rootL rootR
  envL : BorrowEnvironment scopeL (fun _ => True)
  envR : BorrowEnvironment scopeR (fun _ => True)
  tickL : Nat
  tickR : Nat
  fpcrL : BitVec 32
  fpcrR : BitVec 32

structure StagePair {base text scopeL scopeR rootL rootR} (ctx : PairedContext base text scopeL scopeR rootL rootR)
    (s t : State) (off : Nat) (limit : Nat) where
  events : List InstructionObservation
  left : Schedule ctx.envL ctx.tickL ⟨rootL, ctx.fpcrL⟩ events ⟨s, ctx.fpcrL⟩
  right : Schedule ctx.envR ctx.tickR ⟨rootR, ctx.fpcrR⟩ events ⟨t, ctx.fpcrR⟩
  cursorL : RootCursor base scopeL rootL s off
  cursorR : RootCursor base scopeR rootR t off
  bound : events.length ≤ limit

def StagePair.nextLeft {base text scopeL scopeR rootL rootR s t off limit}
    {ctx : PairedContext base text scopeL scopeR rootL rootR} (p : StagePair ctx s t off limit) :=
  ctx.tickL + p.events.length

def StagePair.nextRight {base text scopeL scopeR rootL rootR s t off limit}
    {ctx : PairedContext base text scopeL scopeR rootL rootR} (p : StagePair ctx s t off limit) :=
  ctx.tickR + p.events.length

def StagePair.append {base text scopeL scopeR rootL rootR s t u v off target limit count}
    {ctx : PairedContext base text scopeL scopeR rootL rootR} (p : StagePair ctx s t off limit)
    {ev : List InstructionObservation}
    (l : Schedule ctx.envL p.nextLeft ⟨s, ctx.fpcrL⟩ ev ⟨u, ctx.fpcrL⟩)
    (r : Schedule ctx.envR p.nextRight ⟨t, ctx.fpcrR⟩ ev ⟨v, ctx.fpcrR⟩)
    (a : RootCursor base scopeL rootL u target) (b : RootCursor base scopeR rootR v target)
    (cost : ev.length ≤ count) : StagePair ctx u v target (limit + count) :=
  ⟨p.events ++ ev, p.left.append l, p.right.append r, a, b, by rw [List.length_append]; have := p.bound; omega⟩

theorem StagePair.sameSP {base text scopeL scopeR rootL rootR s t off limit}
    {ctx : PairedContext base text scopeL scopeR rootL rootR} (p : StagePair ctx s t off limit) :
    s.sp = t.sp :=
  p.cursorL.sp.trans ((congrArg (· - 704#64) ctx.agreement.stack).trans p.cursorR.sp.symm)

theorem StagePair.dispatch {base text scopeL scopeR rootL rootR s t stage limit}
    {ctx : PairedContext base text scopeL scopeR rootL rootR} (p : StagePair ctx s t (stageStart stage) limit)
    (ordinary : stage ≠ .decode) :
    ∃ u v, Nonempty (StagePair ctx u v (stageTarget stage) (limit + (stageSetup stage).length + 1)) ∧
      ChildArgs stage base s u ∧ ChildArgs stage base t v ∧
      SameCellsOn scopeL.protected s.mem u.mem ∧ SameCellsOn scopeR.protected t.mem v.mem := by
  obtain ⟨u, v, l, r, a, b, argsL, argsR, frameL, frameR⟩ :=
    p.cursorL.dispatchPair p.cursorR ctx.left ctx.right ordinary ctx.agreement.stack
      ctx.envL ctx.envR p.nextLeft p.nextRight ctx.fpcrL ctx.fpcrR
  have count : (dispatchTrace stage base s.sp).length ≤ (stageSetup stage).length + 1 := by
    cases stage <;> exact Nat.le_refl _
  have next := p.append l r a b count
  exact ⟨u, v, ⟨by simpa only [Nat.add_assoc] using next⟩, argsL, argsR, frameL, frameR⟩

theorem PairedContext.scalars {base text scopeL scopeR rootL rootR}
    (ctx : PairedContext base text scopeL scopeR rootL rootR)
    (a : RootScalars base scopeL rootL) (b : RootScalars base scopeR rootR)
    {x y z w} (decode : decodeCalls (rawEncoding rootL) = some (x,y,z,w))
    (small : ofLE (signatureS rootL) < ScalarAdd.order) :
    ∃ s t, Nonempty (StagePair ctx s t 112
        ((preludeTrace base rootL.sp).length + Crypto.Ed25519.PointDecode.ARM64.instructionBound + 11)) ∧
      (fieldAt s s.sp = x ∧ fieldAt s (s.sp + 32#64) = y ∧
        fieldAt s (s.sp + 64#64) = z ∧ fieldAt s (s.sp + 96#64) = w) ∧
      (fieldAt t t.sp = x ∧ fieldAt t (t.sp + 32#64) = y ∧
        fieldAt t (t.sp + 64#64) = z ∧ fieldAt t (t.sp + 96#64) = w) := by
  obtain ⟨s, t, ev, l, r, lc, rc, leftPoint, rightPoint, cost⟩ :=
    scalar_pair ctx.left ctx.right a b ctx.agreement decode ctx.envL ctx.envR ctx.tickL ctx.tickR ctx.fpcrL ctx.fpcrR
  rw [if_pos small] at lc rc
  exact ⟨s, t, ⟨⟨ev, l, r, lc, rc, cost⟩⟩, leftPoint, rightPoint⟩

end Crypto.Ed25519.Verify.ARM64
