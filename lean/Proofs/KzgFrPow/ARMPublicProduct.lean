import Proofs.KzgFrPow.ARMRoundState
import Proofs.AES128CTR.ARM64PublicFragment
import Proofs.KzgFrMul.ARMTrace

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

namespace Crypto.Kzg.FrPow.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public call_observation_public checkPublicFragment)

theorem Product.public_inputs (site : Product) {base : Word} {s t : State}
    (siteS : s.pc = base + BitVec.ofNat 64 site.prepareOffset)
    (siteT : t.pc = base + BitVec.ofNat 64 site.prepareOffset)
    (sameStack : s.sp = t.sp) :
    PublicRegisters (Crypto.Kzg.FrMul.ARM64.publicArgs false) (site.callee s) (site.callee t) := by
  rcases site.enter s base siteS with ⟨pcS, lrS, x0S, x1S, x2S, _, spS, _⟩
  rcases site.enter t base siteT with ⟨pcT, lrT, x0T, x1T, x2T, _, spT, _⟩
  have samePC := siteS.trans siteT.symm
  refine ⟨pcS.trans pcT.symm, spS.trans (sameStack.trans spT.symm), ?_⟩
  intro r present
  change r ∈ [0#5, 1#5, 2#5, 30#5] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl
  · exact x0S.trans ((congrArg (· + _) sameStack).trans x0T.symm)
  · exact x1S.trans ((congrArg (· + _) sameStack).trans x1T.symm)
  · exact x2S.trans ((congrArg (· + _) sameStack).trans x2T.symm)
  · exact lrS.trans ((congrArg (· + 16#64) samePC).trans lrT.symm)

theorem Product.paired (site : Product) {base : Word} {s t : State} {e : ExponentWords}
    (siteS : s.pc = base + BitVec.ofNat 64 site.prepareOffset)
    (siteT : t.pc = base + BitVec.ofNat 64 site.prepareOffset)
    (leftState : RoundState base e s) (rightState : RoundState base e t)
    (sameStack : s.sp = t.sp)
    (leftCanonical : (Crypto.P256.ModAdd.ARM64.readLimbs s.mem (right site s).base).value < Crypto.Kzg.FrSub.modulus)
    (rightCanonical : (Crypto.P256.ModAdd.ARM64.readLimbs t.mem (right site t).base).value < Crypto.Kzg.FrSub.modulus) :
    ∃ events, events.length = 223 ∧ LinkedExecution (imageAt base) s events (site.result s) ∧
      LinkedExecution (imageAt base) t events (site.result t) := by
  obtain ⟨beforeS, middleS, prepS, bodyS, runS⟩ :=
    site.linked_product_events siteS leftState.code leftState.child leftState.live (site.operands leftState.memory siteS leftCanonical)
  obtain ⟨beforeT, middleT, prepT, bodyT, runT⟩ :=
    site.linked_product_events siteT rightState.code rightState.child rightState.live (site.operands rightState.memory siteT rightCanonical)
  have start : PublicRegisters [] s t := ⟨siteS.trans siteT.symm, sameStack, fun _ h => (List.not_mem_nil h).elim⟩
  have safe : checkPublicFragment [] site.prepare = true := by cases site <;> decide +kernel
  have flags : Crypto.AES128CTR.ARM64.needsFlags site.prepare = false := by cases site <;> decide +kernel
  have samePrefix := replay_public prepS prepT start (by simp [flags]) safe
  have sameBranch : instructionObservation site.call (site.prepared s) =
      instructionObservation site.call (site.prepared t) := by
    cases site <;> exact call_observation_public _ samePrefix.2.pc samePrefix.2.stack
  have sameBody := Crypto.Kzg.FrMul.ARM64.public_trace bodyS bodyT (site.public_inputs siteS siteT sameStack)
  have count : (beforeS ++ [instructionObservation site.call (site.prepared s)] ++ middleS).length = 223 := by
    rw [List.length_append, List.length_append, prepS.event_count, bodyS.event_count,
      Crypto.Kzg.FrMul.ARM64.verified_code.1]
    cases site <;> rfl
  exact ⟨_, count, runS, by rw [samePrefix.1, sameBranch, sameBody]; exact runT⟩

end Crypto.Kzg.FrPow.ARM64
