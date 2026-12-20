import Proofs.KzgVerifyImpl.X86Chain
import Proofs.KzgVerifyImpl.X86Prologue

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsFp12Conjugate (copyWords)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.KzgVerifyImpl.Image

variable {arg : Input} {b : Cpu} {fast : Bool} {auth right : Authority}

open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]

theorem Setup.front (p : Setup l arg base auth a) (q : Setup l arg base auth b) (same : Same a b) :
    ∃ e, List.length e = 11 ∧ Journey base auth a e (start a) ∧ Journey base auth b e (start b) := by
  have left := p.entry
  have right := q.entry
  have x : Effect l (stack a) (memory a) (memory a) := (Trail.refl _ _ _).toEffect
  have y : Effect l (stack b) (memory b) (memory b) := (Trail.refl _ _ _).toEffect
  have h := capture_linked left.regs.pc left.regs.live (left.image _ x) left.code
    (capture_grants auth a left.regs.live left.save)
  have k := capture_linked right.regs.pc right.regs.live (right.image _ y) right.code
    (capture_grants auth b right.regs.live right.save)
  rw [same.sp] at h
  exact ⟨_,rfl,.wrapper h,.wrapper k⟩

theorem Setup.through (p : Setup l arg base auth a) (q : Setup l arg base auth b) (same : Same a b) :
    ∃ e u v, List.length e ≤ 11 + bodyBound ∧
      Journey base auth a e u ∧ Journey base auth b e v ∧ AtExit l arg base a u ∧ AtExit l arg base b v := by
  obtain ⟨e,n,i,j⟩ := p.front q same
  obtain ⟨f,u,v,len,x,y,h,k⟩ := p.body q same p.entry.beginning q.entry.beginning
  exact ⟨e ++ f,u,v,by rw [List.length_append,n];exact Nat.add_le_add_left len _,
    .append i x,.append j y,h,k⟩

#print axioms Setup.front
#print axioms Setup.through

end Crypto.Kzg.VerifyImpl.X86_64.Stages
