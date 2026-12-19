import Proofs.Secp256k1PointMul.ARMBoundaryTrace
import Proofs.Secp256k1PointMul.ARMLoopTrace

namespace Crypto.Secp256k1.PointMul.ARM64

open Arm64 (State)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 17000
set_option maxHeartbeats 10000000

theorem Invocation.execute_pair_bounded {base : BitVec 64} {s t : State}
    (cS : Invocation base s) (cT : Invocation base t) (same : SameEntry s t)
    (p q : Point) (sInput : PointAdd.ARM64.readPoint s (inputBuffer s).base = residues p)
    (tInput : PointAdd.ARM64.readPoint t (inputBuffer t).base = residues q) :
    ∃ a b events, LinkedExecution (imageAt base) s events a ∧ LinkedExecution (imageAt base) t events b ∧
      Result s a (Crypto.P256.ModAdd.ARM64.readLimbs s.mem (scalarBuffer s).base).value p ∧
      Result t b (Crypto.P256.ModAdd.ARM64.readLimbs t.mem (scalarBuffer t).base).value q ∧
      events.length ≤ 4460354 := by
  obtain ⟨a, sEvents, aPath, aResult, count, aTrace⟩ := cS.execute p sInput
  obtain ⟨b, tEvents, bPath, bResult, _, bTrace⟩ := cT.execute q tInput
  obtain ⟨aMid, ao, al, ac, aLoop, aFrame, aPC, aLive, aoEq, acEq, aEq⟩ := aTrace.phases
  obtain ⟨bMid, bo, bl, bc, bLoop, bFrame, bPC, bLive, boEq, bcEq, bEq⟩ := bTrace.phases
  obtain ⟨_, aStart⟩ := cS.start p sInput
  obtain ⟨_, bStart⟩ := cT.start q tInput
  have atStart : LoopPublic (enteredLoop s) (enteredLoop t) :=
    ⟨aStart.stack.trans ((congrArg (fun v => v - 384#64) same.stack).trans bStart.stack.symm),
      aStart.scalar.trans (same.scalar.trans bStart.scalar.symm),
      aStart.output.trans (same.output.trans bStart.output.symm)⟩
  obtain ⟨sameLoop, atEnd⟩ := aLoop.paired atStart bLoop
  have sameEntry := cS.entry_pair cT same aStart.loop.work.active bStart.loop.work.active
  have sameOutput := output_pair (aPC.trans bPC.symm) atEnd.stack atEnd.output aLive bLive
  have sameAll : sEvents = tEvents := by
    rw [aEq, bEq, aoEq, boEq, acEq, bcEq, sameEntry, sameLoop, sameOutput, same.stack, same.ret]
  exact ⟨a, b, sEvents, aPath, sameAll.symm ▸ bPath, aResult, bResult, count⟩

theorem Invocation.execute_pair {base : BitVec 64} {s t : State}
    (cS : Invocation base s) (cT : Invocation base t) (same : SameEntry s t)
    (p q : Point) (sInput : PointAdd.ARM64.readPoint s (inputBuffer s).base = residues p)
    (tInput : PointAdd.ARM64.readPoint t (inputBuffer t).base = residues q) :
    ∃ a b events, LinkedExecution (imageAt base) s events a ∧ LinkedExecution (imageAt base) t events b ∧
      Result s a (Crypto.P256.ModAdd.ARM64.readLimbs s.mem (scalarBuffer s).base).value p ∧
      Result t b (Crypto.P256.ModAdd.ARM64.readLimbs t.mem (scalarBuffer t).base).value q := by
  obtain ⟨l,r,ev,p₀,q₀,rl,rr,_⟩ := cS.execute_pair_bounded cT same p q sInput tInput
  exact ⟨l,r,ev,p₀,q₀,rl,rr⟩

end Crypto.Secp256k1.PointMul.ARM64
