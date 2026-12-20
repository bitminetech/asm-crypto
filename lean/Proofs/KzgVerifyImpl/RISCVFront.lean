import Proofs.KzgVerifyImpl.RISCVChain
import Proofs.KzgVerifyImpl.RISCVPrologue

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

theorem Setup.front (p : Setup l arg base sc a) (q : Setup l arg base sc b) (same : Same a b) :
    ∃ e, List.length e = 18 ∧ Journey base sc a e (start a) ∧ Journey base sc b e (start b) := by
  have left := p.entry
  have right := q.entry
  have x : Effect l (stack a) (memory a) (memory a) := (Trail.refl _ _ _).toEffect
  have y : Effect l (stack b) (memory b) (memory b) := (Trail.refl _ _ _).toEffect
  obtain ⟨e,len,h,k⟩ := capture_paired a b left.regs.pc right.regs.pc same.sp
    (left.image _ x) (right.image _ y) (left.code _ x) (right.code _ y) left.save right.save
  exact ⟨nativeEvents e,by simpa only [nativeEvents,List.length_map] using len,
    .wrapper (left.image _ x) h,.wrapper (right.image _ y) k⟩

theorem Setup.through (p : Setup l arg base sc a) (q : Setup l arg base sc b) (same : Same a b) :
    ∃ e u v, List.length e ≤ 18 + bodyBound ∧
      Journey base sc a e u ∧ Journey base sc b e v ∧ AtExit l arg base a u ∧ AtExit l arg base b v := by
  obtain ⟨e,n,i,j⟩ := p.front q same
  obtain ⟨f,u,v,len,x,y,h,k⟩ := p.body q same p.entry.beginning q.entry.beginning
  exact ⟨e ++ f,u,v,by rw [List.length_append,n];exact Nat.add_le_add_left len _,
    .append i x,.append j y,h,k⟩

#print axioms Setup.front
#print axioms Setup.through

end Crypto.Kzg.VerifyImpl.RISCV64.Stages
