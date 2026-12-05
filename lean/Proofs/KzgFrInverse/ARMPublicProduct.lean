import Proofs.KzgFrInverse.ARMIteration
import Proofs.AES128CTR.ARM64PublicFragment
import Proofs.KzgFrMul.ARMTrace

namespace Crypto.Kzg.FrInverse.ARM64

open Arm64
open Crypto.Kzg.FrPow (ExponentWords)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public call_observation_public)

theorem ProductSite.public_inputs (site : ProductSite) {base : Word} {s t : State}
    (siteS : s.pc = powerBase base + BitVec.ofNat 64 site.prepareOffset)
    (siteT : t.pc = powerBase base + BitVec.ofNat 64 site.prepareOffset)
    (sameStack : s.sp = t.sp) :
    PublicRegisters (Crypto.Kzg.FrMul.ARM64.publicArgs false) (site.callee s) (site.callee t) := by
  rcases site.enter s (powerBase base) siteS with ⟨pcS, lrS, x0S, x1S, x2S, _, spS, _⟩
  rcases site.enter t (powerBase base) siteT with ⟨pcT, lrT, x0T, x1T, x2T, _, spT, _⟩
  have samePC := siteS.trans siteT.symm
  refine ⟨pcS.trans pcT.symm, spS.trans (sameStack.trans spT.symm), ?_⟩
  intro r present
  change r ∈ [0#5, 1#5, 2#5, 30#5] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl
  · exact x0S.trans (sameStack.trans x0T.symm)
  · exact x1S.trans (sameStack.trans x1T.symm)
  · exact x2S.trans ((congrArg (· + _) sameStack).trans x2T.symm)
  · exact lrS.trans ((congrArg (· + 16#64) samePC).trans lrT.symm)

set_option maxRecDepth 8192 in
theorem ProductSite.paired (site : ProductSite) {base : Word} {s t : State} {e : ExponentWords}
    (siteS : s.pc = powerBase base + BitVec.ofNat 64 site.prepareOffset)
    (siteT : t.pc = powerBase base + BitVec.ofNat 64 site.prepareOffset)
    (left : RoundResources base s e) (right : RoundResources base t e)
    (sameStack : s.sp = t.sp) :
    ∃ events, events.length = 222 ∧ LinkedExecution (imageAt base) s events (site.result s) ∧
      LinkedExecution (imageAt base) t events (site.result t) := by
  obtain ⟨beforeS, middleS, prepS, bodyS, runS⟩ :=
    site.linked_product_events siteS left.powerCode left.productCode left.live (left.productMemory.operands site siteS)
  obtain ⟨beforeT, middleT, prepT, bodyT, runT⟩ :=
    site.linked_product_events siteT right.powerCode right.productCode right.live (right.productMemory.operands site siteT)
  have start : PublicRegisters [] s t := ⟨siteS.trans siteT.symm, sameStack, by intro _ h; contradiction⟩
  have safe : Crypto.AES128CTR.ARM64.checkPublicFragment [] (prepareOperands site.rightOffset) = true := by
    cases site <;> decide +kernel
  have samePrefix := (replay_public prepS prepT start (by intro h; contradiction) safe)
  have branchPC := samePrefix.2.pc
  have branchSP := samePrefix.2.stack
  have sameBranch : instructionObservation site.instruction (site.prepare s) =
      instructionObservation site.instruction (site.prepare t) := by
    cases site <;> exact call_observation_public _ branchPC branchSP
  have sameBody := Crypto.Kzg.FrMul.ARM64.public_trace bodyS bodyT (site.public_inputs siteS siteT sameStack)
  have length : (beforeS ++ [instructionObservation site.instruction (site.prepare s)] ++ middleS).length = 222 := by
    rw [List.length_append, List.length_append, prepS.event_count, bodyS.event_count,
      Crypto.Kzg.FrMul.ARM64.verified_code.1]
    cases site <;> rfl
  exact ⟨_, length, runS, by rw [samePrefix.1, sameBranch, sameBody]; exact runT⟩

end Crypto.Kzg.FrInverse.ARM64
