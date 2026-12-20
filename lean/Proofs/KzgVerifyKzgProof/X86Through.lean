import Proofs.KzgVerifyKzgProof.X86Journey

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyKzgProof.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {v : Input} {l : Layout} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.KzgVerifyKzgProof.Image

variable {b : Cpu} {fast : Bool} {auth right : Authority}

variable {c : Phase}

open Wrapper (callPC returnPC delta target call callPush)

open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]

variable {arg : VerifyImpl.Input}
variable {limit : Nat} {u z : Cpu} {r : Route}

noncomputable def decodeBound := KzgValidateG1.X86_64.instructionBound hasADX + Crypto.Kzg.FrFromBytes.X86_64.stepBound

theorem Before.decode (p : Setup l v base auth a) (q : Setup l v base auth b) (same : Same a b)
    (h : Before l v base a s c) (g : Before l v base b t c)
    (choice : c.point ∨ c.scalar) :
    ∃ e u z, List.length e ≤ 6 + decodeBound ∧ Journey base auth s e u ∧ Journey base auth t e z ∧
      Resumed l v base a u c ∧ Resumed l v base b z c := by
  obtain ⟨e,x,y,n,left,right,k,j⟩ := h.paired p.decoder.rights q.decoder.rights same g
  rcases choice with which | which
  · obtain ⟨f,u,z,m,one,two,r,w⟩ := k.point_pair p.decoder q.decoder j which same
    refine ⟨e ++ f,u,z,?_,.append (.wrapper left) (.point c which one),
      .append (.wrapper right) (.point c which two),r,w⟩
    rw [List.length_append]
    exact Nat.add_le_add n (m.trans (Nat.le_add_right _ _))
  · obtain ⟨f,u,z,o,d,m,one,two,r,w⟩ := k.scalar_pair p.decoder q.decoder j which same
    refine ⟨e ++ f,u,z,?_,.append (.wrapper left) (.scalar c which o one),
      .append (.wrapper right) (.scalar c which d two),r,w⟩
    rw [List.length_append]
    exact Nat.add_le_add n (m.trans (Nat.le_add_left _ _))

def Continue (l : Layout) (v : Input) (base : Address) (auth : Authority) (a b : Cpu) (c : Phase) (limit : Nat) : Prop :=
  ∀ {s t}, Before l v base a s c → Before l v base b t c →
    Complete l v base auth a b s t limit

noncomputable def more (n : Nat) := 6 + decodeBound + (2 + (9 + n))

theorem Setup.precede (p : Setup l v base auth a) (q : Setup l v base auth b) (same : Same a b)
    (c : Phase) (choice : c.point ∨ c.scalar)
    (tail : Continue l v base auth a b c.next limit) :
    Continue l v base auth a b c (more limit) := by
  intro s t h g
  obtain ⟨e,x,y,n,left,right,k,j⟩ := h.decode p q same g choice
  obtain ⟨f,m,one,two⟩ := k.branch_pair p.decoder.rights.entry q.decoder.rights.entry j p.decoder.rights.branches
  have rest : Complete l v base auth a b (Wrapper.tested c x) (Wrapper.tested c y) (9 + limit) := by
    by_cases ok : c.status v = 0
    · exact (tail (k.advance ok) (j.advance ok)).weaken (Nat.le_add_left _ _)
    · exact (Rejected.complete p q same (k.reject ok) (j.reject ok)).weaken (Nat.le_add_right _ _)
  have size : List.length f ≤ 2 := m.le
  exact (rest.prepend size (.wrapper one) (.wrapper two)).prepend n left right

noncomputable def finalBound := 6 + (Crypto.Kzg.VerifyImpl.X86_64.Stages.instructionBound + 9)

theorem Setup.verify (p : Setup l v base auth a) (q : Setup l v base auth b) (same : Same a b) :
    Continue l v base auth a b .verify finalBound := by
  intro s t h g
  obtain ⟨e,x,y,n,left,right,k,j⟩ := h.paired p.decoder.rights q.decoder.rights same g
  obtain ⟨f,u,z,m,one,two,r,w⟩ := k.worker_pair p q j same
  obtain ⟨first,da,xa⟩ := k.worker_inputs p.decoder.rights.entry
  obtain ⟨second,db,xb⟩ := j.worker_inputs q.decoder.rights.entry
  have pa := k.worker_setup p.decoder.rights.entry (p.worker k da) xa
  have pb := j.worker_setup q.decoder.rights.entry (q.worker j db) xb
  exact ((r.complete p q same w).prepend m (.worker _ pa.entry one) (.worker _ pb.entry two)).prepend n (.wrapper left) (.wrapper right)

#print axioms Before.decode
#print axioms Setup.precede
#print axioms Setup.verify

end Crypto.Kzg.VerifyKzgProof.X86_64.Stages
