import Proofs.Secp256k1ECDH.X86PublicSerialize
import Proofs.Secp256k1PointMul.X86Public

namespace Crypto.Secp256k1.ECDH.X86_64

open Crypto.Secp256k1.PublicKey (orderWords valid)
open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Secp256k1.PointMul.X86_64 (restoreCode)
set_option maxRecDepth 23000
set_option maxHeartbeats 7000000

theorem accepted_pair {base : Val} {a b : Authority} {s t : Cpu}
    [Prefix s] (c : Entry base a s) [Prefix t] (d : Entry base b t) (placeS : Placement base a s) (placeT : Placement base b t)
    (litS : TableValues base s) (litT : TableValues base t) (extents : AffineCodeExtents base)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (openTrace : prefixEvents s = prefixEvents t)
    (output : s.regs.get .rdx = t.regs.get .rdx)
    (yesS : valid (inputValue s) = true) (yesT : valid (inputValue t) = true) :
    ∃ outS outT events, LinkedReplay (family base) a s events outS ∧ LinkedReplay (family base) b t events outT := by
  have ps := prepare_mul c yesS
  have pt := prepare_mul d yesT
  have ms := enter_mul c placeS yesS
  have mt := enter_mul d placeT yesT
  have prepSP := ps.stack.trans ((congrArg (· - 344#64) sp).trans pt.stack.symm)
  have childPublic : PointMul.X86_64.SamePublic (mulEntered s) (mulEntered t) :=
    ⟨ms.stack.trans ((congrArg (· - 8#64) prepSP).trans mt.stack.symm),
      ms.result.trans ((congrArg (· + 128#64) prepSP).trans mt.result.symm),
      ms.first.trans ((congrArg (· + 0#64) prepSP).trans mt.first.symm),
      (ms.second rfl).trans ((congrArg (· + 32#64) prepSP).trans (mt.second rfl).symm),
      ms.link.trans mt.link.symm⟩
  obtain ⟨ks, gs⟩ := child_input c placeS litS yesS
  obtain ⟨kt, gt⟩ := child_input d placeT litT yesT
  obtain ⟨mS, mT, me, mrunS, mrunT, mrS, mrT⟩ :=
    PointMul.X86_64.execute_pair (mul_child_invocation c litS placeS yesS)
      (mul_child_invocation d litT placeT yesT) (peerPoint s) (peerPoint t) gs gt childPublic
  rw [ks] at mrS
  rw [kt] at mrT
  have initialS := (mul_call_replay c yesS).append (embed_mul mrunS)
  have initialT := (mul_call_replay d yesT).append (embed_mul mrunT)
  have beforeS := mul_return_pc c placeS yesS mrS
  have beforeT := mul_return_pc d placeT yesT mrT
  have mulSP := (mul_return_stack c placeS yesS mrS).trans
    ((congrArg (· - 344#64) sp).trans (mul_return_stack d placeT yesT mrT).symm)
  have as0 := enter_affine c placeS yesS mrS
  have at0 := enter_affine d placeT yesT mrT
  have affinePublic : PointAffine.X86_64.SameEntry (affineEntered mS) (affineEntered mT) :=
    ⟨as0.pc.trans at0.pc.symm, as0.stack.trans ((congrArg (· - 8#64) mulSP).trans at0.stack.symm),
      as0.first.trans ((congrArg (· + 128#64) mulSP).trans at0.first.symm),
      as0.result.trans ((congrArg (· + 224#64) mulSP).trans at0.result.symm), as0.link.trans at0.link.symm⟩
  let invS := affine_child_invocation c placeS litS extents yesS mrS initialS
  let invT := affine_child_invocation d placeT litT extents yesT mrT initialT
  obtain ⟨aS, aT, ae, arunS, arunT, arS, arT⟩ := invS.execute_pair invT affinePublic
  have throughS := (affine_call_replay c placeS yesS mrS initialS).append (embed_affine arunS)
  have throughT := (affine_call_replay d placeT yesT mrT initialT).append (embed_affine arunT)
  obtain ⟨finishS, _, _⟩ := success_finish_replay c placeS yesS mrS invS arS throughS
  obtain ⟨finishT, _, _⟩ := success_finish_replay d placeT yesT mrT invT arT throughT
  obtain ⟨pcS, spS, liveS, ptrS, _, _⟩ := affine_ready c placeS yesS mrS invS arS
  obtain ⟨pcT, spT, liveT, ptrT, _, _⟩ := affine_ready d placeT yesT mrT invT arT
  have serialPair : SerializePair aS aT := ⟨pcS.trans pcT.symm,
    spS.trans ((congrArg (· - 344#64) sp).trans spT.symm), ptrS.trans (output.trans ptrT.symm), liveS, liveT⟩
  have ser := serialize_public serialPair
  have stateS := serialized_state aS liveS
  have stateT := serialized_state aT liveT
  have returnPC : (serialized aS).rip = (serialized aT).rip := by rw [stateS.2.2.2.2.1, stateT.2.2.2.2.1, serialPair.pc]
  have returnSP : (serialized aS).regs.get .rsp = (serialized aT).regs.get .rsp := by rw [stateS.2.1, stateT.2.1, serialPair.stack]
  have endTrace := restore_public returnPC returnSP stateS.2.2.2.2.2 stateT.2.2.2.2.2
  have gateTrace := gate_public ((enter_native c).pc.trans (enter_native d).pc.symm) (enter_native c).live (enter_native d).live
  have setupTrace := setup_public c d sp yesS yesT
  have mulTrace := Child.events_public .multiply (ps.pc.trans pt.pc.symm) prepSP ps.live pt.live
  have affineTrace := Child.events_public .affine (beforeS.trans beforeT.symm) mulSP mrS.live mrT.live
  have left := throughS.append finishS
  have right := throughT.append finishT
  rw [← openTrace, ← gateTrace, ← setupTrace, ← mulTrace, ← affineTrace, ← ser, ← endTrace] at right
  exact ⟨_, _, _, left, right⟩

end Crypto.Secp256k1.ECDH.X86_64
