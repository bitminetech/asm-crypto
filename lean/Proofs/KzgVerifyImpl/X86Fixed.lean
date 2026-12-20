import Proofs.KzgVerifyImpl.X86Front
import Proofs.BlsCoreVerifyPoint.X86Journey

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
open Crypto.X86_64.SHA (stablePlatform)
open Crypto.BlsXmd.X86_64 (stable_of_platform)
variable [FeatureProfile]

def Fixed (s t : Cpu) := stablePlatform t = stablePlatform s

theorem Journey.fixed {e} (h : Journey base auth s e t) : Fixed s t := by
  induction h with
  | wrapper r => exact stable_of_platform r.keeps_platform
  | neg r => exact stable_of_platform (Crypto.KzgFrNeg.X86_64.Replay.keeps_platform r)
  | canon cpu _ path =>
    obtain ⟨_,_,_,r,_,rfl⟩ := path
    subst_vars
    exact stable_of_platform r.linked.keeps_platform
  | mulP r =>
    unfold MulPPath at r
    split at r <;> exact stable_of_platform r.keeps_platform
  | addP r =>
    unfold AddPPath at r
    split at r <;> exact stable_of_platform r.keeps_platform
  | flip r => exact stable_of_platform r.keeps_platform
  | mulQ r =>
    obtain ⟨_,_,_,path⟩ := r
    exact stable_of_platform path.platform
  | addQ _ path => exact stable_of_platform path.platform
  | pairing _ path _ => exact stable_of_platform path.platform
  | append _ _ a b => exact Eq.trans b a

#print axioms Journey.fixed

end Crypto.Kzg.VerifyImpl.X86_64.Stages
