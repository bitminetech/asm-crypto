import Proofs.KzgFft.ARMReversalPair
import Proofs.KzgG1Fft.ARMTransform

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.ARM64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Cursor (word)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents)


open Crypto.Kzg.BatchInverse (write_of_perm exec_of_perm)
variable {c : Context} {s t : State} {es : Events}


def reversalProgram (c : Context) (_ : Unit) := Crypto.KzgBitReversal.ARM64.image (revAt c)

abbrev ReversePath (c : Context) := Crypto.ARM64.Linked.LinkedExecution (reversalProgram c)

theorem preserveReverse (h : Ready c s) (path : ReversePath c s es t) :
    Ready c t ∧ ∀ p, (view t).perm p = (view s).perm p := by
  have perm := path.keeps_permissions
  refine ⟨⟨h.layout,path.keeps_code h.code,?_,
    fun p hp => (write_of_perm perm _ _).trans (h.write p hp)⟩,perm⟩
  intro p hp
  exact Crypto.BlsFp2Inverse.ARM64.keeps_read path p 1 (h.read p hp)
def reversalCost (k : Nat) := Crypto.KzgBitReversal.ARM64.stepBound k 144

theorem reverse_pair {d : Context} (same : Public c d)
    (a : Dispatched c s) (b : Dispatched d t) (r : ReversalImage c) (q : ReversalImage d) :
    ∃ u v events, ReversePath c s events u ∧ ReversePath d t events v ∧
      events.length ≤ reversalCost c.req.k ∧ StageEntry c u ∧ StageEntry d v := by
  have addr : revAt c = revAt d := by rw [revAt,revAt,same.base]
  have state : s.readReg64 .x0 = t.readReg64 .x0 := by rw [a.state,b.state,same.req]
  have count : s.readReg64 .x1 = t.readReg64 .x1 := by rw [a.count,b.count,same.req]
  have stride : s.readReg64 .x2 = t.readReg64 .x2 := by rw [a.stride,b.stride,strideAt,strideAt,same.base]
  have bits : c.req.k = d.req.k := congrArg Request.k same.req
  have stack : s.sp = t.sp := by rw [a.stack,b.stack,same.stack]
  have ret : s.readReg64 .lr = t.readReg64 .lr := by rw [a.ret,b.ret,same.base]
  obtain ⟨u,v,es,x,y,le,lft,rgt⟩ := Crypto.KzgBitReversal.ARM64.paired_at
    (a.invocation r) (b.invocation q) addr (imageAt := reversalProgram c) (r := ())
    rfl stack state count stride ret bits rfl
  have e : reversalProgram c = reversalProgram d := by
    funext i
    unfold reversalProgram
    rw [addr]
  have right : ReversePath d t es v := by rw [ReversePath,← e];exact y
  obtain ⟨p,uPerm⟩ := preserveReverse a.ready x
  obtain ⟨q',vPerm⟩ := preserveReverse b.ready right
  exact ⟨u,v,es,x,right,le,a.resume r p uPerm lft,b.resume q q' vPerm rgt⟩

#print axioms reverse_pair

end Crypto.Kzg.G1Fft.ARM64
