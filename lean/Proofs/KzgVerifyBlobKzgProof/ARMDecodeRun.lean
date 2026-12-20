import Proofs.KzgValidateG1.ARMSerial
import Proofs.KzgVerifyBlobKzgProof.ARMPointSite
import Proofs.KzgVerifyBlobKzgProof.ARMPointResult

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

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


structure Decoder (l : Layout) (v : Input) (base : Address) (fast : Bool) (a : State) : Prop where
  rights : Rights l v base a
  point : ∀ {s c}, Launched l v base fast a s c → c.point → PointSite (base + BitVec.ofInt 64 (delta c)) s

theorem Launched.point_pair (p : Decoder l v base fast a) (q : Decoder l v base fast b)
    (h : Launched l v base fast a s c) (g : Launched l v base fast b t c)
    (which : c.point) (same : Same a b) :
    ∃ e u z, List.length e ≤ KzgValidateG1.ARM64.instructionBound ∧
      LinkedExecution (KzgValidateG1.ARM64.imageAt (base + BitVec.ofInt 64 (delta c))) s e u ∧
      LinkedExecution (KzgValidateG1.ARM64.imageAt (base + BitVec.ofInt 64 (delta c))) t e z ∧
      Resumed l v base fast a u c ∧ Resumed l v base fast b z c := by
  have w := h.point_resources p.rights.entry which (p.point h which)
  have y := g.point_resources q.rights.entry which (q.point g which)
  have shared := h.point_public p.rights.entry q.rights.entry g which same
  obtain ⟨u,z,e,first,second,bound,r1,r2⟩ := KzgValidateG1.ARM64.paired_serial w y shared
  exact ⟨e,u,z,bound,first,second,h.point_resume p.rights.entry which first r1,
    g.point_resume q.rights.entry which second r2⟩

#print axioms Launched.point_pair

end Crypto.Kzg.VerifyBlobKzgProof.ARM64.Stages
