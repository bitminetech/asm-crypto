import Proofs.KzgVerifyKzgProof.RISCVThrough

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyKzgProof.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {v : Input} {l : Layout} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.KzgVerifyKzgProof.Image

variable {b : CPU}

variable {c : Phase}

open Wrapper (callPC returnPC delta entered)

open Crypto.Baseline (BorrowScope)
variable {sc : BorrowScope}

variable {arg : VerifyImpl.Input}

open Crypto.RISCV64.SailPort (Machine SystemRegistersAgree)
open Crypto.BlsClearCofactor.RISCV64 (Ambient Live Trace)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.Kzg.VerifyImpl.RISCV64.Stages (Log Allowed)
open Crypto.BlsG2Uncompress.RISCV64 (Walk)
variable {e f : Log} {ops : Trace} {m n d : Machine} {x y u z r o : CPU}
  {ctx left right : Ambient sc} {tick limit : Nat}


noncomputable def bodyBound := more (more (more (more finalBound)))
noncomputable def instructionBound := 26 + (16 + bodyBound)

theorem Program.continuation (p : Program l v base sc a) (q : Program l v base sc b) (same : Same a b) :
    Continue l v base a b sc .commitment bodyBound := by
  intro s t x y m n h g lx ly left right tick
  exact p.precede q same .commitment (.inl (.inl rfl))
    (p.precede q same .z (.inr (.inl rfl))
      (p.precede q same .y (.inr (.inr rfl))
        (p.precede q same .proof (.inl (.inr rfl)) (p.verify q same)))) h g lx ly left right tick

theorem Program.serial (p : Program l v base sc a) (q : Program l v base sc b) (same : Same a b)
    (lx : Live sc m a a) (ly : Live sc n b b) (left right : Ambient sc) :
    Complete l v base a b left right 0 m a a n b b instructionBound := by
  have pa := p.setup.decoder.rights.entry
  have pb := q.setup.decoder.rights.entry
  obtain ⟨e,len,i,j⟩ := pa.begin_pair pb same.sp
  obtain ⟨f,size,k,l'⟩ := pa.first_pair pb pa.prepared_pc pb.prepared_pc
  obtain ⟨d,r,k',o,one,two⟩ := wrapper_pair p q
    (Trail.refl _ _ _ _).toEffect (Trail.refl _ _ _ _).toEffect (i.append k) (j.append l') lx ly left right 0
  have rest : Complete l v base a b left right (0 + (nativeEvents (e ++ f)).length)
      d (testedA a) r k' (testedA b) o (16 + bodyBound) := by
    by_cases room : required ≤ v.capacity
    · exact (p.continuation q same (pa.before room) (pb.before room) one.live two.live left right _).weaken
        (Nat.le_add_left _ _)
    · have bad := Nat.lt_of_not_le room
      exact (Closing.complete p q same (pa.reject bad) (pb.reject bad) one.live two.live left right _).weaken
        (Nat.le_add_right _ _)
  have bound : (nativeEvents (e ++ f)).length ≤ 26 := by
    rw [nativeEvents,List.length_map,List.length_append,len,size]
  exact rest.prepend bound one two

#print axioms Program.continuation
#print axioms Program.serial

end Crypto.Kzg.VerifyKzgProof.RISCV64.Stages
