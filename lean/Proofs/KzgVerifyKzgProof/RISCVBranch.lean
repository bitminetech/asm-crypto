import Proofs.KzgVerifyKzgProof.RISCVDecide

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

open Wrapper (tested testLog failurePC)

theorem Resumed.branch (p : Entry l v base a) (h : Resumed l v base a s c) :
    Replay base s (testLog s) (tested c s) :=
  Wrapper.test_linked c s h.localTest h.pc (p.image _ h.step.trail.toEffect) (p.code _ h.step.trail.toEffect)

theorem Resumed.branch_pair (p : Entry l v base a) (q : Entry l v base b)
    (h : Resumed l v base a s c) (g : Resumed l v base b t c) :
    ∃ e, List.length e = 1 ∧
      Replay base s e (tested c s) ∧
      Replay base t e (tested c t) := by
  have eq : (testLog s) = (testLog t) := by
    rw [testLog,testLog,h.pc,g.pc]
  exact ⟨_,rfl,h.branch p,by rw [eq];exact g.branch q⟩

#print axioms Resumed.branch
#print axioms Resumed.branch_pair

end Crypto.Kzg.VerifyKzgProof.RISCV64.Stages
