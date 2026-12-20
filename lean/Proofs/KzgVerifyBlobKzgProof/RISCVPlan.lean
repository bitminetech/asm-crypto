import Proofs.KzgVerifyBlobKzgProof.RISCVWorkerPair
import Proofs.KzgVerifyBlobKzgProof.RISCVParseBack
import Proofs.KzgVerifyBlobKzgProof.RISCVParseTest
import Proofs.KzgVerifyBlobKzgProof.RISCVEvalBack

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Stages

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
open Crypto.KzgVerifyBlobKzgProof.Image

variable {b : CPU}

variable {c : Phase}

open Wrapper (callPC returnPC delta entered)

open Crypto.Baseline (BorrowScope)
variable {sc : BorrowScope}

variable {img : Crypto.Kzg.Challenge.RISCV64.Image}

structure Plan (img : Crypto.Kzg.Challenge.RISCV64.Image) (l : Layout) (v : Input) (base : Address) (sc : BorrowScope) (a : CPU) : Prop
    extends Setup l v base sc a where
  grants : CalcGrants l v base a
  aligned : (stack a).sp.toNat % 16 = 0
  parse : ∀ {s}, Launched l v base a s .parse →
    Crypto.Kzg.BlobToPoly.RISCV64.BlobVerifierSite (base + BitVec.ofInt 64 (Wrapper.delta .parse)) s
  hash : ∀ {s}, CalcLaunch l v base a s .challenge →
    Crypto.Kzg.Challenge.RISCV64.BlobVerifierSite img (base + BitVec.ofInt 64 (Wrapper.Follow.delta .challenge)) (hashView img base s)
  geometry : ∀ {s} (h : CalcLaunch l v base a s .challenge),
    (hashCall decoder.rights.entry h (hash h)).Placement
  evaluate : ∀ {s}, CalcLaunch l v base a s .evaluate →
    ∃ machine, Crypto.Kzg.Evaluate.RISCV64.BlobEvalSite (base + BitVec.ofInt 64 (Wrapper.Follow.delta .evaluate)) s machine

theorem Plan.entry (p : Plan img l v base sc a) : Entry l v base a :=
  p.decoder.rights.entry

#print axioms Plan.entry

end Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Stages
