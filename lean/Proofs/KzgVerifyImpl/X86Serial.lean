import Proofs.KzgVerifyImpl.X86Fixed
import Proofs.KzgVerifyImpl.X86Close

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

noncomputable def instructionBound : Nat := 11 + bodyBound + 8

theorem Setup.serial (p : Setup l arg base auth a) (q : Setup l arg base auth b) (same : Same a b) :
    ∃ e u v, List.length e ≤ instructionBound ∧
      Journey base auth a e u ∧ Journey base auth b e v ∧
      Outcome l arg a u ∧ Outcome l arg b v := by
  obtain ⟨e,s,t,bound,left,right,h,k⟩ := p.through q same
  obtain ⟨f,len,x,y,i,j⟩ := close_pair p.entry q.entry h k same.sp
  refine ⟨e ++ f,_,_,?_,.append left (.wrapper x),
    .append right (.wrapper y),i,j⟩
  simp only [List.length_append,len]
  exact Nat.add_le_add_right bound _

#print axioms Setup.serial

end Crypto.Kzg.VerifyImpl.X86_64.Stages
