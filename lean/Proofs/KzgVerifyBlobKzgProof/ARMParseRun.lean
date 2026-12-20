import Proofs.KzgVerifyBlobKzgProof.ARMPlan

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
inductive Parsing (base : Address) : State → (List InstructionObservation) → State → Prop where
  | pass {t e} (c : Crypto.Kzg.BlobToPoly.ARM64.Invocation (base + BitVec.ofInt 64 (Wrapper.delta .parse)))
      (r : Crypto.Kzg.BlobToPoly.ARM64.SerialResult c t e) : Parsing base c.cpu e t

def parseLimit : Nat := 276 * 4096 + 21

theorem Launched.parse_run (p : Plan img l v base fast a) (q : Plan img l v base fast b) (same : Same a b)
    (h : Launched l v base fast a s .parse) (g : Launched l v base fast b t .parse) :
    ∃ e u z, List.length e ≤ parseLimit ∧ Parsing base s e u ∧ Parsing base t e z ∧
      AfterParse l v base fast a u ∧ AfterParse l v base fast b z := by
  have left := p.parse h
  have right := q.parse g
  obtain ⟨u,z,e,r,w⟩ := parse_pair p.entry h left q.entry g right same
  exact ⟨e,u,z,r.bounded,.pass (parseCall p.entry h left) r,
    .pass (parseCall q.entry g right) w,parse_back p.entry h left r,parse_back q.entry g right w⟩

#print axioms Launched.parse_run

end Crypto.Kzg.VerifyBlobKzgProof.ARM64.Stages
