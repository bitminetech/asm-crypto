import Proofs.BlsHashToG2Point.ARMXmdWorker
import Proofs.BlsHashToG2Point.ARMSuffix

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.ARM64.Stages

open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsXmd.ARM64 (Context)

theorem lift_reads {m n : Arm64.Memory}
    (same : ∀ p, m.canRead p 1 = true → n.canRead p 1 = true)
    (p : Address) (k : Nat) (read : m.canRead p k = true) : n.canRead p k = true := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    have head : m.canRead p 1 = true := by
      simp only [Arm64.Memory.canRead,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,
        Bool.and_eq_true,Bool.and_true] at read ⊢
      exact ⟨read.1.1,read.2.1⟩
    have tail : m.canRead (p+1#64) k = true := by
      simp only [Arm64.Memory.canRead,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,
        Bool.and_eq_true] at read ⊢
      exact ⟨read.1.2,read.2.2⟩
    have h := same p head
    have t := ih (p+1#64) tail
    simp only [Arm64.Memory.canRead,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,
      Bool.and_eq_true,Bool.and_true] at h t ⊢
    exact ⟨⟨h.1,t.1⟩,h.2,t.2⟩

theorem xmd_retained {c : Context} {s t : Arm64.State} {e : List InstructionObservation}
    (path : c.Path s e t) : Retained s.mem t.mem := by
  induction path with
  | localRun p _ _ => exact linked_retained p
  | accelerated _ _ run =>
    have a := Crypto.Kzg.Challenge.ARM64.Accelerated.grants run.observed
    exact ⟨funext (fun p => (a p).1),lift_reads (fun p => (a p).2)⟩
  | append _ _ x y => exact x.trans y

variable {l : Layout} {base top : BitVec 64} {s t : Arm64.State} {c : Context}
  {g : Grant l c top} {e : List InstructionObservation}

theorem after_expansion (r : Expanded g s t e)
    (stack : s.sp = top)
    (work : s.readReg64 .x21 = l.work.base) (point : s.readReg64 .x22 = l.point)
    (link : s.readReg64 .lr = base + 80#64) :
    Cursor l base top t .field0 t := by
  have h := r.result

  exact ⟨h.returned.trans link,h.abi.stack.trans stack,(congrFun h.abi.nonvolatile 3).trans work,
    (congrFun h.abi.nonvolatile 4).trans point,h.live,rfl,rfl,rfl,rfl,.start _,r.data,by intro;contradiction⟩

theorem expansion_frame (r : Expanded g s t e)
    (bound : ∀ p, c.sc.exclusive p → l.work.Contains p ∨ (stackRegion top 2912).Contains p) :
    Footprint l top 2912 s.mem t.mem .field0 := by
  refine ⟨?_,?_⟩
  · exact xmd_retained (c := c) r.path
  · intro p work stack _
    have cell := r.path.frame p (fun hit => (bound p hit).elim work stack)
    exact cell

#print axioms lift_reads
#print axioms xmd_retained
#print axioms after_expansion
#print axioms expansion_frame

end Crypto.BlsHashToG2Point.ARM64.Stages
