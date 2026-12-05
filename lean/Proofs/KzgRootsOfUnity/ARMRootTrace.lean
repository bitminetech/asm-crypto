import Proofs.KzgRootsOfUnity.ARMRootValue
import Proofs.KzgRootsOfUnity.ARMPureTrace

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.ARM64

open Arm64 (State)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (call_observation_public)

theorem power_call_events {s t : State} (pc : s.pc = t.pc) (stack : s.sp = t.sp) :
    powerCallTrace s = powerCallTrace t := by
  have argsPc : (powerArgs s).pc = (powerArgs t).pc := congrArg (· + 12#64) pc
  have argsSp : (powerArgs s).sp = (powerArgs t).sp := stack
  rw [powerCallTrace, powerCallTrace, powerCall, power_argument_events pc stack, call_observation_public _ argsPc argsSp]

theorem root_power_paired {base : Word} {s t u v : State} {order : Nat}
    (left : RootPhase base s u order) (right : RootPhase base t v order)
    (aPc : s.pc = base + 0x80#64) (bPc : t.pc = base + 0x80#64)
    (aLive : s.status = .Running) (bLive : t.status = .Running)
    (stack : s.sp = t.sp)
    (aImage : (imageAt base .roots).CodeLoaded s.mem) (bImage : (imageAt base .roots).CodeLoaded t.mem) :
    ∃ events, events.length ≤ 4 + Crypto.Kzg.FrPow.ARM64.stepBound ∧
      LinkedExecution (imageAt base) s events u ∧ LinkedExecution (imageAt base) t events v := by
  obtain ⟨frontA, _, _⟩ := power_site aPc aImage aLive
  obtain ⟨frontB, _, _⟩ := power_site bPc bImage bLive
  obtain ⟨asp, adst, asrc, aexp, _, _, _, _⟩ := power_args_effect s
  obtain ⟨bsp, bdst, bsrc, bexp, _, _, _, _⟩ := power_args_effect t
  obtain ⟨events, count, powerA, powerB⟩ := Crypto.Kzg.FrPow.ARM64.power_paired left.args right.args
    (exponent_fits _) (asp.trans (stack.trans bsp.symm))
    (adst.trans ((congrArg (· + 32#64) stack).trans bdst.symm))
    (asrc.trans ((congrArg (· + 32#64) stack).trans bsrc.symm))
    (aexp.trans (stack.trans bexp.symm)) (left.link.trans right.link.symm)
  have leftTrace := frontA.append (lift_power powerA)
  have rightTrace := frontB.append (lift_power powerB)
  rw [← left.finish] at leftTrace
  rw [← right.finish, ← power_call_events (aPc.trans bPc.symm) stack] at rightTrace
  refine ⟨_, ?_, leftTrace, rightTrace⟩
  have prefixLength : (powerCallTrace s).length = 4 := by
    simp only [powerCallTrace, List.length_append, List.length_singleton,
      Crypto.HMACSHA256.ARM64.decodedEvents_length]
    rfl
  rw [List.length_append, prefixLength]
  exact Nat.add_le_add_left count _

end Crypto.Kzg.RootsOfUnity.ARM64
