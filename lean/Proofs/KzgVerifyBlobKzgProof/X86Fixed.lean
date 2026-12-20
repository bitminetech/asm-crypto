import Proofs.KzgVerifyImpl.X86Fixed
import Proofs.KzgVerifyBlobKzgProof.X86Journey

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages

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
open Crypto.KzgVerifyBlobKzgProof.Image

variable {b : Cpu} {fast : Bool} {auth right : Authority}

variable {c : Phase}

open Wrapper (callPC returnPC delta target call callPush)

open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]

variable {arg : VerifyImpl.Input}

open Crypto.X86_64.SHA (stablePlatform)
open Crypto.BlsXmd.X86_64 (stable_of_platform)

theorem Journey.fixed {e} (h : Journey base auth s e t) : stablePlatform t = stablePlatform s := by
  induction h with
  | wrapper r => exact stable_of_platform r.keeps_platform
  | point _ _ r => exact stable_of_platform r.keeps_platform
  | parse r =>
    cases r with | pass _ _ h => exact stable_of_platform h.platform
  | hash r =>
    cases r with | pass _ _ _ h => exact congrArg Prod.fst h.result.platform
  | evaluate r =>
    cases r with | pass _ _ _ h => exact h.platform
  | worker _ _ r => exact r.fixed
  | append _ _ i j => exact j.trans i

theorem Journey.direction {e} (h : Journey base auth s e t) (df : s.flags.df = false) :
    t.flags.df = false :=
  (congrArg (fun x => x.2.2.2.2) h.fixed).trans df

#print axioms Journey.fixed
#print axioms Journey.direction

end Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages
