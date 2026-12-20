import Proofs.KzgVerifyBlobKzgProof.ARMWorkerPair
import Proofs.KzgVerifyBlobKzgProof.ARMParseBack
import Proofs.KzgVerifyBlobKzgProof.ARMParseTest
import Proofs.KzgVerifyBlobKzgProof.ARMEvalBack

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.VerifyBlobKzgProof.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {v : Input} {l : Layout} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.KzgVerifyBlobKzgProof.Image

variable {b : State}

open Crypto.BlsHashToG2Point.ARM64 (returned)
variable {fast : Bool}

variable {c : Phase}

open Wrapper (callPC returnPC delta entered)


variable {img : Crypto.Kzg.Challenge.ARM64.Image}

structure Plan (img : Crypto.Kzg.Challenge.ARM64.Image) (l : Layout) (v : Input) (base : Address) (fast : Bool) (a : State) : Prop
    extends Setup l v base fast a where
  grants : CalcGrants l v base a
  aligned : (stack a).sp.toNat % 16 = 0
  profile : img.fast = fast
  parse : ∀ {s}, Launched l v base fast a s .parse →
    Crypto.Kzg.BlobToPoly.ARM64.BlobVerifierSite (base + BitVec.ofInt 64 (Wrapper.delta .parse)) s
  hash : ∀ {s}, CalcLaunch l v base fast a s .challenge →
    Crypto.Kzg.Challenge.ARM64.BlobVerifierSite img (base + BitVec.ofInt 64 (Wrapper.Follow.delta .challenge)) s
  evaluate : ∀ {s}, CalcLaunch l v base fast a s .evaluate →
    Crypto.Kzg.Evaluate.ARM64.BlobEvalSite (base + BitVec.ofInt 64 (Wrapper.Follow.delta .evaluate)) s

theorem Plan.entry (p : Plan img l v base fast a) : Entry l v base a :=
  p.decoder.rights.entry

#print axioms Plan.entry

end Crypto.Kzg.VerifyBlobKzgProof.ARM64.Stages
