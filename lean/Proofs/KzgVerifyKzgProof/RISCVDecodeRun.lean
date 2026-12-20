import Proofs.KzgVerifyKzgProof.RISCVScalarSite
import Proofs.KzgVerifyKzgProof.RISCVScalarPublic
import Proofs.KzgVerifyKzgProof.RISCVScalarResult
import Proofs.KzgVerifyKzgProof.RISCVPointSite
import Proofs.KzgVerifyKzgProof.RISCVPointResult

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyKzgProof.RISCV64.Stages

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
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.KzgVerifyKzgProof.Image

variable {b : CPU}

variable {c : Phase}

open Wrapper (callPC returnPC delta entered)


structure Decoder (l : Layout) (v : Input) (base : Address) (a : CPU) : Prop where
  rights : Rights l v base a
  point : ∀ {s c}, Launched l v base a s c → c.point → PointSite (base + BitVec.ofInt 64 (delta c)) s
  scalar : ∀ {s c}, Launched l v base a s c → c.scalar → Scalar.Site (base + BitVec.ofInt 64 (delta c)) s

theorem Launched.scalar_pair (p : Decoder l v base a) (q : Decoder l v base b)
    (h : Launched l v base a s c) (g : Launched l v base b t c)
    (which : c.scalar) (same : Same a b) :
    ∃ e u z, ∃ (w : Crypto.Kzg.BlobToPoly.RISCV64.Parser.Passing (base + BitVec.ofInt 64 (delta c)) s) (y : Crypto.Kzg.BlobToPoly.RISCV64.Parser.Passing (base + BitVec.ofInt 64 (delta c)) t),
      List.length e ≤ Crypto.Kzg.FrFromBytes.RISCV64.stepBound ∧
      Crypto.Kzg.VerifyKzgProof.RISCV64.Scalar.Execution w e u ∧ Crypto.Kzg.VerifyKzgProof.RISCV64.Scalar.Execution y e z ∧
      Resumed l v base a u c ∧ Resumed l v base b z c := by
  let w := scalarCall p.rights.entry h which (p.scalar h which)
  let y := scalarCall q.rights.entry g which (q.scalar g which)
  have shared := h.scalar_public p.rights.entry q.rights.entry g which same w y
  obtain ⟨u,e,first⟩ := Crypto.Kzg.VerifyKzgProof.RISCV64.Scalar.execute w
  obtain ⟨z,d,second⟩ := Crypto.Kzg.VerifyKzgProof.RISCV64.Scalar.execute y
  have eq := Crypto.Kzg.VerifyKzgProof.RISCV64.Scalar.matched shared first.trace second.trace
  subst d
  exact ⟨e,u,z,w,y,first.bounded,first,second,h.scalar_resume p.rights.entry which first,
    g.scalar_resume q.rights.entry which second⟩

#print axioms Launched.scalar_pair

end Crypto.Kzg.VerifyKzgProof.RISCV64.Stages
