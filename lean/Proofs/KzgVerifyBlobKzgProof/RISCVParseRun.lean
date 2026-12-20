import Proofs.KzgVerifyBlobKzgProof.RISCVPlan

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
inductive Parsing (base : Address) : CPU → (List (List Access)) → CPU → Prop where
  | pass {t e} (c : Crypto.Kzg.BlobToPoly.RISCV64.Invocation (base + BitVec.ofInt 64 (Wrapper.delta .parse)))
      (r : Crypto.Kzg.BlobToPoly.RISCV64.SerialResult c t e) : Parsing base c.cpu e t

def parseLimit : Nat := 2048 * 4096 + 36

theorem Launched.parse_run (p : Plan img l v base sc a) (q : Plan img l v base sc b) (same : Same a b)
    (h : Launched l v base a s .parse) (g : Launched l v base b t .parse) :
    ∃ e u z, List.length e ≤ parseLimit ∧ Parsing base s e u ∧ Parsing base t e z ∧
      AfterParse l v base a u ∧ AfterParse l v base b z := by
  have left := p.parse h
  have right := q.parse g
  obtain ⟨u,z,e,r,w⟩ := parse_pair p.entry h left q.entry g right same
  exact ⟨e,u,z,r.bounded,.pass (parseCall p.entry h left) r,
    .pass (parseCall q.entry g right) w,parse_back p.entry h left r,parse_back q.entry g right w⟩

#print axioms Launched.parse_run

end Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Stages
