import Proofs.KzgVerifyKzgProof.X86Through
import Proofs.KzgVerifyKzgProof.X86Inspect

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

noncomputable def bodyBound := more (more (more (more finalBound)))
noncomputable def instructionBound := 14 + (5 + (9 + bodyBound))

theorem Setup.continuation (p : Setup l v base auth a) (q : Setup l v base auth b) (same : Same a b) :
    Continue l v base auth a b .commitment bodyBound := by
  intro s t x y
  exact p.precede q same .commitment (.inl (.inl rfl))
    (p.precede q same .z (.inr (.inl rfl))
      (p.precede q same .y (.inr (.inr rfl))
        (p.precede q same .proof (.inl (.inr rfl)) (p.verify q same)))) x y

theorem Setup.serial (p : Setup l v base auth a) (q : Setup l v base auth b) (same : Same a b) :
    Complete l v base auth a b a b instructionBound := by
  have x := p.decoder.rights.entry
  have y := q.decoder.rights.entry
  obtain ⟨e,n,left,right⟩ := x.begin_pair y same.sp
  obtain ⟨f,m,one,two⟩ := x.first_pair y x.prepared_pc y.prepared_pc
  have rest : Complete l v base auth a b (testedA a) (testedA b) (9 + bodyBound) := by
    by_cases room : required ≤ v.capacity
    · exact (p.continuation q same (x.before room) (y.before room)).weaken (Nat.le_add_left _ _)
    · have bad := Nat.lt_of_not_le room
      exact (Closing.complete p q same (x.reject bad) (y.reject bad)).weaken (Nat.le_add_right _ _)
  have size : List.length e ≤ 14 := by rw [n];decide
  exact (rest.prepend m.le (.wrapper one) (.wrapper two)).prepend size (.wrapper left) (.wrapper right)

#print axioms Setup.continuation
#print axioms Setup.serial

end Crypto.Kzg.VerifyKzgProof.X86_64.Stages
