import Proofs.BlsG1Mul.ARMStandardFinishGroup
import Proofs.BlsG1Mul.ARMStandardGrants
import Proofs.BlsG1Mul.ARMStandardCallSaved

set_option autoImplicit false
set_option maxRecDepth 14000

namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.Baseline
open Crypto.BlsG1Double (pointRegion)
open Crypto.ARM64.Imported (InstructionObservation)

def outputRegion (s : State) := pointRegion (s.readReg64 .x19)

structure OutputResources (base : Word) (s : State) : Prop where
  valid : (outputRegion s).Valid
  away : (activeStack s).Disjoint (outputRegion s)
  poolAway : ∀ op, (outputRegion s).Disjoint (BlsG1Add.Standard.ARM64.constantPool (addBase base) op)
  oneAway : (outputRegion s).Disjoint (BlsG1Add.Standard.ARM64.onePool (addBase base))
  codeAway : ∀ image, (outputRegion s).Disjoint (BlsG1Add.Standard.ARM64.imageRegion (addBase base) image)
  write : ∀ p, (outputRegion s).Contains p → s.mem.canWrite p 1 = true
  aligned : (s.readReg64 .x19).toNat % 8 = 0

theorem OutputResources.after {base : Word} {s t : State} {events : List InstructionObservation}
    (res : OutputResources base s) (path : LinkedExecution base s events t)
    (stack : t.sp = s.sp) (result : t.readReg64 .x19 = s.readReg64 .x19) : OutputResources base t := by
  have region : outputRegion t = outputRegion s := by simp [outputRegion, result]
  have active : activeStack t = activeStack s := by simp [activeStack,stack]
  refine ⟨region ▸ res.valid, by rw [active,region]; exact res.away, (fun op => region ▸ res.poolAway op),
    region ▸ res.oneAway, fun image => region ▸ res.codeAway image, ?_, by rw [result]; exact res.aligned⟩
  intro p hit
  rw [path.keeps_write p 1]
  exact res.write p (region ▸ hit)

theorem OutputResources.entered {base : Word} {s : State}
    (res : OutputResources base s) (pc : s.pc = base+404#64)
    (loaded : (program base).CodeLoaded s.mem) (live : s.status = .Running) :
    FinishOutput base (Child.finish.entered s) := by
  have prep := Child.prepared .finish pc
  have r19 := (Child.saved .finish s).1
  have path := Child.replay .finish pc loaded live
  have resources := res.after path prep.stack r19
  have dst : (Child.finish.entered s).readReg64 .x2 = (Child.finish.entered s).readReg64 .x19 := by
    simpa only [Child.finish, if_true] using (prep.result (by decide)).trans r19.symm
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [dst] using resources.valid
  · simpa only [dst] using resources.away
  · intro op; simpa only [dst,outputRegion] using resources.poolAway op
  · simpa only [dst] using resources.oneAway
  · intro image; simpa only [dst] using resources.codeAway image
  · intro p hit; apply resources.write p; simpa only [outputRegion, ← dst] using hit
  · simpa only [dst] using resources.aligned


#print axioms OutputResources.after
#print axioms OutputResources.entered
end Crypto.BlsG1Mul.ARM64.Standard
