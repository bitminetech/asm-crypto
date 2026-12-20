import Proofs.KzgVerifyKzgProof.RISCVBegin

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

attribute [local irreducible] start prepared testedA

theorem Entry.first_run (p : Entry l v base a) (pos : (prepared a).pc = base + 42#64) :
    Replay base (prepared a) (firstLog (prepared a)) (testedA a) := by
  have frame : Effect l v (stack a) (memory a) (memory (prepared a)) := by
    unfold prepared
    exact p.effect.toEffect
  unfold testedA
  apply Wrapper.first_linked _ pos (p.image _ frame) (p.code _ frame)
  apply Wrapper.first_grants
  rw [p.scratch]
  exact retained_access frame.access _ p.headerRead

theorem Entry.first_pair (p : Entry l v base a) (q : Entry l v base b)
    (pa : (prepared a).pc = base + 42#64) (pb : (prepared b).pc = base + 42#64) :
    ∃ e : List (List Access), e.length = 5 ∧
      Replay base (prepared a) e (testedA a) ∧ Replay base (prepared b) e (testedA b) := by
  have eq : firstLog (prepared a) = firstLog (prepared b) := by
    rw [firstLog,firstLog,pa,pb,p.scratch,q.scratch]
  exact ⟨_,rfl,p.first_run pa,by rw [eq]; exact q.first_run pb⟩

#print axioms Entry.first_run
#print axioms Entry.first_pair

end Crypto.Kzg.VerifyKzgProof.RISCV64.Stages
