import Proofs.KzgVerifyImpl.RISCVFixed
import Proofs.KzgVerifyImpl.RISCVClose

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.KzgVerifyImpl.Image

variable {arg : Input} {b : CPU}

open Crypto.Baseline (BorrowScope)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents Observation)
variable {sc : BorrowScope}

noncomputable def instructionBound : Nat := 18 + bodyBound + 15

theorem Setup.serial (p : Setup l arg base sc a) (q : Setup l arg base sc b) (same : Same a b) :
    ∃ e u v, List.length e ≤ instructionBound ∧
      Journey base sc a e u ∧ Journey base sc b e v ∧
      Outcome l arg a u ∧ Outcome l arg b v := by
  obtain ⟨e,s,t,bound,left,right,h,k⟩ := p.through q same
  obtain ⟨f,len,x,y,i,j⟩ := close_pair p.entry q.entry h k left.fixed right.fixed same.sp
  refine ⟨e ++ nativeEvents f,_,_,?_,.append left (.wrapper (p.entry.image _ (h.1.effect p.entry)) x),
    .append right (.wrapper (q.entry.image _ (k.1.effect q.entry)) y),i,j⟩
  simp only [nativeEvents,List.length_map,List.length_append,len]
  exact Nat.add_le_add_right bound _

#print axioms Setup.serial

end Crypto.Kzg.VerifyImpl.RISCV64.Stages
