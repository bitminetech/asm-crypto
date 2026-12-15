import Proofs.BlsSkToPk.ARMFinish

namespace Crypto.BlsSkToPk.ARM64
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsG1Uncompress.ARM64 (setupEvents)
open Crypto.BlsG1Compress.ARM64 (SerialResult)

set_option maxRecDepth 18000
set_option maxHeartbeats 4400000

variable {base : Address} {s t x : State}

theorem delivered (r : Resources base s) (ok : accepted (key s) = true)
    (h : AtCompress base s t) (res : SerialResult (compressBase base) t x) : Post s x.mem := by
  have value := res.value
  rw [h.parts.2.1] at value
  refine ⟨?_,?_,?_⟩
  · intro bytes eq
    have spec : reference (key s) = some (BlsG1Compress.reference (BlsG1Compress.ARM64.point t)) :=
      (compress_product h.value ok).2
    exact value.trans (Option.some.inj (spec.symm.trans eq))
  · rw [accepted_status,ok]
    simp
  · intro p outside away
    have no : ¬(BlsG1Compress.ARM64.frame t).Contains p := by
      rw [h.parts.2.2]
      exact fun hit => outside (r.good.inside 464 1488 (by change _ ≤ 2368;decide) p hit)
    exact (res.outside p no (by rw [h.parts.2.1];exact away)).trans (h.frame p outside)

theorem exit_success (r : Resources base s) (ok : accepted (key s) = true)
    (h : AtCompress base s t) (res : SerialResult (compressBase base) t x) :
    Exit base s (runDecoded success x) := by
  obtain ⟨val,m,sp,pos,l⟩ := success_effect x
  refine ⟨by rw [pos,res.returns,h.link,BitVec.add_assoc];rfl,
    sp.trans (res.abi.stack.trans h.stack),l.trans res.live,
    by rw [val,accepted_status,ok];rfl,by rw [m];exact delivered r ok h res,?_⟩
  intro p hit
  have fit : 2272+96 ≤ (layoutAt s).bytes := by change _ ≤ 2368;decide
  have no : ¬(BlsG1Compress.ARM64.frame t).Contains p := by
    rw [h.parts.2.2]
    exact fun z => r.good.separate 464 1488 _ _ (by decide) fit p ⟨z,hit⟩
  have away : ¬(BlsG1Compress.ARM64.output t).Contains p := by
    rw [h.parts.2.1]
    exact fun z => r.outputSeparate p z (.inr (r.good.inside _ _ fit p hit))
  rw [m,res.outside p no away]
  exact h.saved p hit

def completionTrace (base : Address) (s : State) :=
  setupEvents (layoutAt s).low (base+180#64) 1 ++ exitTrace base s

theorem complete {e} (r : Resources base s) (ok : accepted (key s) = true)
    (h : AtCompress base s t) (res : SerialResult (compressBase base) t x)
    (path : LinkedExecution (imageAt base) s e x) :
    LinkedExecution (imageAt base) s (e ++ completionTrace base s) (returned (runDecoded success x)) ∧
    Result s (returned (runDecoded success x)) := by
  have ex := exit_success r ok h res
  have pos := res.returns.trans h.link
  have step := segment fragments.2.2.2.2.2.2.2.2.2.2.2.1 pos (path.keeps_code r.loaded) ex.live
  rw [success_events,pos,res.abi.stack,h.stack] at step
  obtain ⟨done,out⟩ := finish r (path.append step) ex
  rw [List.append_assoc] at done
  exact ⟨done,out⟩

end Crypto.BlsSkToPk.ARM64
