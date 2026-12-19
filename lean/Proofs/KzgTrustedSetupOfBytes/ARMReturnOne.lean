import Proofs.BlsG1Uncompress.ARMPlatformPath
import Proofs.KzgTrustedSetupOfBytes.ARMSiteOne

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.TrustedSetupOfBytes.ARM64.Stages.G1

open Crypto.Baseline (Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {v : Input} {l : Layout v} {a s t : State} {base : Crypto.Baseline.Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)


variable {b : State}

variable {fast : Bool}
variable {c : Series} {n : Nat} {i : Fin c.count}
open Wrapper (setupPC loopPC callPC returnPC argsPC nextPC bumpPC)

open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsG1Uncompress.ARM64

variable {e : List InstructionObservation} {u : State}

theorem written (p : Entry l base a) (j : Landed l base fast a s t c i) (w : c.width = 48) (run : ParseRun (target c base) t e u) :
    ItemEffect (c := c) l (stack a) i (memory s) (memory u) := by
  apply ItemEffect.prepend_link (n := memory t) _ p.inputs.room j.access j.outside
  apply p.inputs.item_effect (c := c) i (depth := 1440) (by change 1440 ≤ 1920;decide) (BlsHashToG2Point.ARM64.Stages.linked_retained run.run)
  intro x outside away
  have f : ¬(frame t).Contains x := by rw [region_frame j];exact outside
  have g : ¬(output t).Contains x := by rw [region_out j w];exact away
  exact run.frame x (fun z => z.elim g f)

theorem decoded (p : Entry l base a) (h : AtCall l base fast a s c i) (j : Landed l base fast a s t c i) (sz : Sized v) (w : c.width = 48) (answer : ParseAnswer t u) :
    Parsed v l.out (memory u) (c.position i) (u.readReg64 .x0) := by
  have bytes := encoding p h j sz w
  refine Parsed.first (l := l) (i := i) w
    (answer.status.trans (congrArg BlsG1Uncompress.status bytes)) ?_
  intro q good
  have pt := answer.point q (by rw [bytes];exact good)
  rw [← j.output]
  exact pt

theorem back (p : Entry l base a) (h : AtCall l base fast a s c i) (j : Landed l base fast a s t c i) (sz : Sized v) (w : c.width = 48)
    (run : ParseRun (target c base) t e u) (answer : ParseAnswer t u) :
    Back l base fast a u c i := by
  have r := answer.returned
  have g := h.progress.regs
  apply h.back p (r.pc.trans j.link) _ _ (written p j w run) (decoded p h j sz w answer)
  · refine ⟨r.key.trans (j.lagrange.trans g.lagrange),r.message.trans (j.monomial.trans g.monomial),
      r.signature.trans (j.second.trans g.second),r.work.trans (j.destination.trans g.output),?_,r.live,?_⟩
    · rw [r.stack,j.sp]
      change (stack a).body - 0#64 = (stack a).body
      bv_omega

    · exact j.fixed.trans (.of_full (path_platform run.run))
  · exact ⟨r.index.trans j.cursor.count,r.output.trans j.cursor.data,fun m => r.offset.trans (j.cursor.output m)⟩

#print axioms written
#print axioms decoded
#print axioms back

end Crypto.Kzg.TrustedSetupOfBytes.ARM64.Stages.G1
