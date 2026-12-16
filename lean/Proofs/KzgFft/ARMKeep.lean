import Proofs.KzgFft.ARMFieldPair
import Proofs.BlsFp2Inverse.ARMStage
set_option autoImplicit false
namespace Crypto.Kzg.Fft.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000


variable {c : Context} {s t : State} {es : List (InstructionObservation)}

theorem Ready.next (h : Ready c s) (path : c.Path s es t)
    (same : Unchanged c.req c.frame (view s) (view t)) : Ready c t := by
  have z := h.constants
  exact ⟨h.layout,h.product,z,h.poolAligned,path.keeps_code h.mulCode,
    fun p hp => Crypto.BlsFp2Inverse.ARM64.keeps_read path p 1 (h.poolRead p hp),
    (same.limbs z.valid z.away z.frozen (by change 32 ≤ 40;decide)).trans h.modulusMatches,
    (same.word z.valid z.away z.frozen 32 (by change 32+8 ≤ 40;decide)).trans h.inverseMatches,
    h.aligned,path.keeps_code h.code,
    fun p hp => Crypto.BlsFp2Inverse.ARM64.keeps_read path p 1 (h.read p hp),
    fun p hp => (write_of_perm path.keeps_permissions _ _).trans (h.write p hp),
    h.addition,h.subtraction,path.keeps_code h.addCode,path.keeps_code h.subCode⟩

def captured (c : Context) := Crypto.ARM64.Imported.runDecoded setup c.entry

def rootData (c : Context) := values c.req.roots (view c.entry) (2^c.req.k)

structure Active (c : Context) (s : State) : Prop where
  ready : Ready c s
  saved : ∀ p, c.frame.savedArea.Contains p → (view s).cells p = (view (captured c)).cells p
  stable : Represents (cells c.req.roots (view s)) (rootData c)
  frame : Unchanged c.req c.frame (view c.entry) (view s)

theorem Active.step (a : Active c s) (path : c.Path s es t)
    (same : Preserved c.req c.frame (view s) (view t)) : Active c t := by
  refine ⟨a.ready.next path same.frame,fun p hp => (same.saved p hp).trans (a.saved p hp),?_,
    a.frame.trans same.frame⟩
  intro i hi
  have l := a.ready.layout
  have hit := l.valid.root (i := i) hi
  have z := l.root hi
  have keep := same.frame.limbs z.valid
    (fun p hp => l.apart p (.inl (hit p hp.2)) hp.1)
    (fun p hp h => l.valid.fixed p (hit p h) hp) (Nat.le_of_eq z.width.symm)
  exact (congrArg Crypto.P256.ModAdd.Words.value keep).trans (a.stable i hi)

theorem Active.same (a : Active c s) (path : c.Path s es t) (equal : t.mem = s.mem) :
    Active c t := a.step path (.same (by unfold view;rw [equal]))

#print axioms Active.step
end Crypto.Kzg.Fft.ARM64
