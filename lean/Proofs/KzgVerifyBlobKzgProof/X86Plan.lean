import Proofs.KzgVerifyBlobKzgProof.X86WorkerPair
import Proofs.KzgVerifyBlobKzgProof.X86ParseBack
import Proofs.KzgVerifyBlobKzgProof.X86ParseTest
import Proofs.KzgVerifyBlobKzgProof.X86EvalBack

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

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

variable {img : Crypto.Kzg.Challenge.X86_64.Image}

structure SubAuthority (child parent : Authority) : Prop where
  read : ∀ p, child.readable p → parent.readable p
  write : ∀ p, child.writable p → parent.writable p
  exec : ∀ p, child.executable p → parent.executable p


structure Plan (img : Crypto.Kzg.Challenge.X86_64.Image) (l : Layout) (v : Input) (base : Address) (auth : Authority) (a : Cpu) : Prop
    extends Setup l v base auth a where
  grants : CalcGrants l v base hasADX auth a
  aligned : (stack a).sp.toNat % 16 = 8
  profile : img.accelerated = hasADX
  direction : a.flags.df = false
  parse : ∀ {s}, Launched l v base hasADX a s .parse →
    ∃ child, SubAuthority child auth ∧ Crypto.Kzg.BlobToPoly.X86_64.BlobVerifierSite (Wrapper.target .parse hasADX base) s child
  hash : ∀ {s}, CalcLaunch l v base hasADX a s .challenge →
    ∃ child, SubAuthority child auth ∧ Crypto.Kzg.Challenge.X86_64.BlobVerifierSite img (Wrapper.Follow.target .challenge hasADX base) s child
  evaluate : ∀ {s}, CalcLaunch l v base hasADX a s .evaluate →
    ∃ child, SubAuthority child auth ∧ Crypto.Kzg.Evaluate.X86_64.BlobEvalSite (Wrapper.Follow.target .evaluate hasADX base) s hasADX child

theorem Plan.entry (p : Plan img l v base auth a) : Entry l v base hasADX auth a :=
  p.decoder.rights.entry

#print axioms Plan.entry

end Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages
