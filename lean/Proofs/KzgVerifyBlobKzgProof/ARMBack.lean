import Proofs.KzgVerifyBlobKzgProof.Decode
import Proofs.KzgVerifyBlobKzgProof.ARMInvoke

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyBlobKzgProof.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {v : Input} {l : Layout} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.KzgVerifyBlobKzgProof.Image

variable {b : State}

open Crypto.BlsHashToG2Point.ARM64 (returned)
variable {fast : Bool}

variable {c : Phase}

open Wrapper (callPC returnPC delta entered)


open Crypto.BlsCoreVerifyPoint (Child)

structure Restored (s t : State) : Prop where
  pc : t.pc = s.readReg64 .lr
  sp : t.sp = s.sp
  live : t.status = .Running
  saved : ∀ i : Fin 12, t.readReg64 (Crypto.HMACSHA256.ARM64.savedRegister i.val) =
    s.readReg64 (Crypto.HMACSHA256.ARM64.savedRegister i.val)
  fixed : Fixed false s t

theorem Restored.regs (h : Launched l v base fast a s c) (r : Restored s t) :
    Registers l (stack a) t false := by
  have sp : t.sp = (stack a).body := by
    rw [r.sp,h.sp]
    exact BitVec.sub_zero _
  exact ⟨sp,(r.saved 2).trans h.settings,(r.saved 3).trans h.blob,
    (r.saved 4).trans h.commitment,(r.saved 5).trans h.proof,(r.saved 7).trans h.valid,
    ⟨(r.saved 9).trans h.area,(r.saved 8).trans h.poly⟩,r.live⟩

theorem Launched.resume {d : Nat} (p : Entry l v base a) (h : Launched l v base fast a s c)
    (r : Restored s t) (run : Child (stack a) d (l.worker.slot c.slot) (memory s) (memory t))
    (result : Parsed l v (memory t) (t.readReg64 .x0) c) : Resumed l v base fast a t c := by
  obtain ⟨tr,patch⟩ := Trail.decode p.inputs h.step.room run
  refine ⟨r.pc.trans h.link,r.regs h,
    ⟨h.step.room,h.step.trail.trans tr,h.step.saved.trans patch.saved,?_⟩,
    h.ready.keep (p.inputs.valid.worker h.step.room) patch,result⟩

  exact h.step.fixed.trans ⟨r.fixed.platform,r.fixed.vectors,fun _ => r.fixed.scalar rfl,
    r.fixed.fpsr,r.fixed.threadPointer⟩

#print axioms Restored.regs
#print axioms Launched.resume

end Crypto.Kzg.VerifyBlobKzgProof.ARM64.Stages
