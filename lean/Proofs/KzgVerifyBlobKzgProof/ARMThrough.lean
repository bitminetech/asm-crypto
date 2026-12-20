import Proofs.KzgVerifyBlobKzgProof.ARMJourney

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


variable {arg : VerifyImpl.Input}
variable {limit : Nat} {u z : State} {r : Route}

noncomputable def decodeBound := KzgValidateG1.ARM64.instructionBound

theorem Before.decode (p : Setup l v base fast a) (q : Setup l v base fast b) (same : Same a b)
    (h : Before l v base fast a s c) (g : Before l v base fast b t c)
    (choice : c.point) :
    ∃ e u z, List.length e ≤ 6 + decodeBound ∧ Journey base s e u ∧ Journey base t e z ∧
      Resumed l v base fast a u c ∧ Resumed l v base fast b z c := by
  obtain ⟨e,x,y,n,left,right,k,j⟩ := h.paired p.decoder.rights q.decoder.rights same g
  obtain ⟨f,u,z,m,one,two,r,w⟩ := k.point_pair p.decoder q.decoder j choice same
  refine ⟨e ++ f,u,z,?_,.append (.wrapper left) (.point c choice one),
    .append (.wrapper right) (.point c choice two),r,w⟩
  rw [List.length_append]
  exact Nat.add_le_add n m

def Continue (l : Layout) (v : Input) (base : Address) (fast : Bool) (a b : State) (c : Phase) (limit : Nat) : Prop :=
  ∀ {s t}, Before l v base fast a s c → Before l v base fast b t c →
    Complete l v base fast a b s t limit

noncomputable def more (n : Nat) := 6 + decodeBound + (2 + (9 + n))

theorem Setup.precede (p : Setup l v base fast a) (q : Setup l v base fast b) (same : Same a b)
    (c : Phase) (choice : c.point)
    (tail : Continue l v base fast a b c.next limit) :
    Continue l v base fast a b c (more limit) := by
  intro s t h g
  obtain ⟨e,x,y,n,left,right,k,j⟩ := h.decode p q same g choice
  obtain ⟨f,m,one,two⟩ := k.branch_pair p.decoder.rights.entry q.decoder.rights.entry j same.sp
  have rest : Complete l v base fast a b (Wrapper.tested c x) (Wrapper.tested c y) (9 + limit) := by
    by_cases ok : c.status v = 0
    · exact (tail (k.advance ok) (j.advance ok)).weaken (Nat.le_add_left _ _)
    · exact (Rejected.complete p q same (k.reject ok) (j.reject ok)).weaken (Nat.le_add_right _ _)
  have size : List.length f ≤ 2 := by rw [m];decide
  exact (rest.prepend size (.wrapper one) (.wrapper two)).prepend n left right

noncomputable def finalBound := 6 + (Crypto.Kzg.VerifyImpl.ARM64.Stages.instructionBound + 9)

theorem Setup.verify (p : Setup l v base fast a) (q : Setup l v base fast b) (same : Same a b) :
    Continue l v base fast a b .verify finalBound := by
  intro s t h g
  obtain ⟨e,x,y,n,left,right,k,j⟩ := h.paired p.decoder.rights q.decoder.rights same g
  obtain ⟨f,u,z,m,one,two,r,w⟩ := k.worker_pair p q j same
  exact ((r.complete p q same w).prepend m (.worker one) (.worker two)).prepend n (.wrapper left) (.wrapper right)

#print axioms Before.decode
#print axioms Setup.precede
#print axioms Setup.verify

end Crypto.Kzg.VerifyBlobKzgProof.ARM64.Stages
