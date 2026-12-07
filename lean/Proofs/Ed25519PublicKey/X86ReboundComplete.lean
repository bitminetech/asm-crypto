import Proofs.Ed25519PublicKey.X86ReboundEpilogue

namespace Crypto.Ed25519.PublicKey.X86_64.Rebound

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.SHA512Block.X86_64 (seedCall seedCallAccess)
open Crypto.Ed25519.PublicKey (reference)

def reboundReturned (windows : Bool) (base : Val) (expanded : Cpu) :=
  run publicKeyRestore (reboundEncoderDone windows base expanded)

private theorem encodeDoneStack {windows base auth root expanded seed}
    (d : LateEncoder windows base auth root expanded seed) :
    (reboundEncoderDone windows base expanded).regs.get .rsp = root.regs.get .rsp - 248#64 := by
  have cut (sp : Val) : sp - 256#64 + 8#64 = sp - 248#64 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  exact d.result.tail.sp.trans ((congrArg (· + 8#64) d.dispatch.stack).trans (cut _))

private theorem handoffsBound (s : Cpu) : (reboundEncoderCallEvents s).length = 3 := rfl

private theorem epilogueBound (s : Cpu) : (observeScalarCode publicKeyRestore s).length = 9 := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem reboundPublicKey_matched {windows base auth s t seedS seedT}
    (entryS : CallerExpandMemory windows base auth s) (entryT : CallerExpandMemory windows base auth t)
    (expandS : ExpandAdmission windows base auth (publicExpandEntry s) seedS)
    (expandT : ExpandAdmission windows base auth (publicExpandEntry t) seedT)
    (a : LateResources windows base auth s) (b : LateResources windows base auth t)
    (incomingS : RootReturnResources auth s) (incomingT : RootReturnResources auth t)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (input : s.regs.get .rdi = t.regs.get .rdi)
    (output : s.regs.get .rsi = t.regs.get .rsi)
    (pointTarget : canonical (base + 2640#64) = true) :
    ∃ events xs xt, Replay windows base auth s events (reboundReturned windows base xs) ∧
      Replay windows base auth t events (reboundReturned windows base xt) ∧
      ReboundResult s (reboundReturned windows base xs) seedS ∧
      ReboundResult t (reboundReturned windows base xt) seedT ∧ events.length ≤ 80000000 := by
  obtain ⟨_, xs, xt, headS, headT, p, q, cHead⟩ :=
    reboundRootThroughPoint_matched entryS entryT expandS expandT stack input pointTarget
  have x := reboundLate_point a entryS.top p headS
  have y := reboundLate_point b entryT.top q headT
  obtain ⟨_, midS, midT, cMid⟩ := reboundPoint_matched x y p q stack
  have pointS := headS.append midS
  have pointT := headT.append midT
  obtain ⟨l, callS⟩ := reboundLate_encoder a entryS.top p x pointS
  obtain ⟨r, callT⟩ := reboundLate_encoder b entryT.top q y pointT
  have siteS := x.full.linkedReturn.trans p.link
  have siteT := y.full.linkedReturn.trans q.link
  have spS := reboundLate_pointStack p x
  have spT := reboundLate_pointStack q y
  have calls := reboundEncoderCall_public (siteS.trans siteT.symm)
    (spS.trans ((congrArg (· - 248#64) stack).trans spT.symm)) x.full.live y.full.live
  have beforeS := pointS.append callS
  have callT' : Replay windows base auth (reboundPointDone xt) (reboundEncoderCallEvents (reboundPointDone xs))
      (reboundEncoderEntry xt) := calls.symm ▸ callT
  have beforeT := pointT.append callT'
  obtain ⟨_, encS, encT, cEnc⟩ :=
    reboundEncoderTrace_matched l.dispatch r.dispatch l.result r.result stack output
  have throughS := beforeS.append encS
  have throughT := beforeT.append encT
  have pcS := l.result.tail.pc.trans l.dispatch.link
  have pcT := r.result.tail.pc.trans r.dispatch.link
  have stackS := encodeDoneStack l
  have stackT := encodeDoneStack r
  have keptS := reboundLate_keepsSaved a entryS.top p x headS l.dispatch ⟨_, beforeS.toLinked⟩
  have keptT := reboundLate_keepsSaved b entryT.top q y headT r.dispatch ⟨_, beforeT.toLinked⟩
  obtain ⟨endS, resultS⟩ := reboundEpilogue a entryS.top incomingS throughS pcS stackS l.result.tail.live keptS l.reference
  obtain ⟨endT, resultT⟩ := reboundEpilogue b entryT.top incomingT throughT pcT stackT r.result.tail.live keptT r.reference
  have endEvents := reboundEpilogue_observed (pcS.trans pcT.symm)
    (stackS.trans ((congrArg (· - 248#64) stack).trans stackT.symm)) l.result.tail.live r.result.tail.live
  have endT' := endEvents.symm ▸ endT
  refine ⟨_, xs, xt, throughS.append endS, throughT.append endT', resultS, resultT, ?_⟩
  simp only [List.length_append, List.length_singleton, epilogueBound, show ∀ u : Cpu, (observeScalarCode publicKeyEncodeArgs u).length = 2 from fun _ => rfl]
  omega

end Crypto.Ed25519.PublicKey.X86_64.Rebound
