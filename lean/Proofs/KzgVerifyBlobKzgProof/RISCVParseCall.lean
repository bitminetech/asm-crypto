import Proofs.KzgVerifyBlobKzgProof.RISCVParseResult
import Proofs.KzgVerifyBlobKzgProof.RISCVInvoke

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


open Crypto.Kzg.BlobToPoly.RISCV64 (BlobVerifierSite Invocation SamePublic serial_pair SerialResult inputs)

variable (p : Entry l v base a) (h : Launched l v base a s .parse) (site : BlobVerifierSite (base + BitVec.ofInt 64 (Wrapper.delta .parse)) s)

def parseCall := site.call p.inputs ⟨p.inputs.valid,h.step.room⟩ h.pc
    h.sp (by change 336 ≤ 4064;decide) h.actual.1 h.actual.2.2

theorem parse_inputs :
    inputs (parseCall p h site) = Crypto.Kzg.ComputeCells.fields v.blob :=
  site.input p.inputs ⟨p.inputs.valid,h.step.room⟩ h.pc
    h.sp (by change 336 ≤ 4064;decide) h.actual.1 h.actual.2.2
    (h.step.trail.data p.inputs p.data.data)

theorem parse_pair (q : Entry l v base b) (g : Launched l v base b t .parse)
    (other : BlobVerifierSite (base + BitVec.ofInt 64 (Wrapper.delta .parse)) t) (same : Same a b) :
    ∃ x y events, SerialResult (parseCall p h site) x events ∧
      SerialResult (parseCall q g other) y events := by
  apply serial_pair
  refine ⟨h.sp.trans (Eq.trans ?_ g.sp.symm),h.actual.2.2.trans g.actual.2.2.symm,
    h.actual.1.trans g.actual.1.symm,h.actual.2.1.trans g.actual.2.1.symm,rfl,
    h.link.trans g.link.symm,(parse_inputs p h site).trans (parse_inputs q g other).symm⟩
  simp only [stack,Stack.child,Stack.body,same.sp]

#print axioms parse_inputs
#print axioms parse_pair

end Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Stages
