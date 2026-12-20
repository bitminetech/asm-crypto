import Proofs.KzgValidateG1.ARMSerial
import Proofs.KzgVerifyKzgProof.ARMScalarSite
import Proofs.KzgVerifyKzgProof.ARMScalarPublic
import Proofs.KzgVerifyKzgProof.ARMScalarResult
import Proofs.KzgVerifyKzgProof.ARMPointSite
import Proofs.KzgVerifyKzgProof.ARMPointResult

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyKzgProof.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {v : Input} {l : Layout} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.KzgVerifyKzgProof.Image

variable {b : State}

open Crypto.BlsHashToG2Point.ARM64 (returned)
variable {fast : Bool}

variable {c : Phase}

open Wrapper (callPC returnPC delta entered)


structure Decoder (l : Layout) (v : Input) (base : Address) (fast : Bool) (a : State) : Prop where
  rights : Rights l v base a
  point : ∀ {s c}, Launched l v base fast a s c → c.point → PointSite (base + BitVec.ofInt 64 (delta c)) s
  scalar : ∀ {s c}, Launched l v base fast a s c → c.scalar → Scalar.Site (base + BitVec.ofInt 64 (delta c)) s

theorem Launched.scalar_pair (p : Decoder l v base fast a) (q : Decoder l v base fast b)
    (h : Launched l v base fast a s c) (g : Launched l v base fast b t c)
    (which : c.scalar) (same : Same a b) :
    ∃ e u z, ∃ (w : Crypto.Kzg.BlobToPoly.ARM64.Parser.Passing (base + BitVec.ofInt 64 (delta c)) s) (y : Crypto.Kzg.BlobToPoly.ARM64.Parser.Passing (base + BitVec.ofInt 64 (delta c)) t),
      List.length e ≤ 268 ∧
      Crypto.Kzg.BlobToPoly.ARM64.Parser.Execution w e u ∧ Crypto.Kzg.BlobToPoly.ARM64.Parser.Execution y e z ∧
      Resumed l v base fast a u c ∧ Resumed l v base fast b z c := by
  let w := scalarCall p.rights.entry h which (p.scalar h which)
  let y := scalarCall q.rights.entry g which (q.scalar g which)
  have shared := h.scalar_public p.rights.entry q.rights.entry g which same w y
  obtain ⟨e,u,first⟩ := Crypto.Kzg.BlobToPoly.ARM64.Parser.execute w
  obtain ⟨d,z,second⟩ := Crypto.Kzg.BlobToPoly.ARM64.Parser.execute y
  have eq := Crypto.Kzg.BlobToPoly.ARM64.Parser.Trace.matched shared first.trace second.trace
  subst d
  exact ⟨e,u,z,w,y,first.bounded,first,second,h.scalar_resume p.rights.entry which first,
    g.scalar_resume q.rights.entry which second⟩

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

#print axioms Launched.scalar_pair
#print axioms Launched.point_pair

end Crypto.Kzg.VerifyKzgProof.ARM64.Stages
