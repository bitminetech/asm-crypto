import Proofs.KzgVerifyBlobKzgProof.X86ParseResult
import Proofs.KzgVerifyBlobKzgProof.X86Invoke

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

variable {b : Cpu} {fast : Bool} {auth right child alt : Authority}


open Crypto.Kzg.BlobToPoly.X86_64 (BlobVerifierSite Invocation SamePublic serial_pair SerialResult inputs)

variable (p : Entry l v base fast auth a) (h : Launched l v base fast a s .parse) (site : BlobVerifierSite (Wrapper.target .parse fast base) s child)

def parseCall := site.call p.inputs ⟨p.inputs.valid,h.step.room⟩ h.pc h.live
    h.sp (by change 200 ≤ 3752;decide) h.actual.1 h.actual.2.2

theorem parse_inputs :
    inputs (parseCall p h site) = Crypto.Kzg.ComputeCells.fields v.blob :=
  site.input p.inputs ⟨p.inputs.valid,h.step.room⟩ h.pc h.live
    h.sp (by change 200 ≤ 3752;decide) h.actual.1 h.actual.2.2
    (h.step.trail.data p.inputs p.data.data)

theorem parse_pair (q : Entry l v base fast right b) (g : Launched l v base fast b t .parse)
    (other : BlobVerifierSite (Wrapper.target .parse fast base) t alt) (same : Same a b) :
    ∃ x y events, SerialResult (parseCall p h site) x events ∧
      SerialResult (parseCall q g other) y events := by
  apply serial_pair
  refine ⟨h.sp.trans (Eq.trans ?_ g.sp.symm),h.actual.2.2.trans g.actual.2.2.symm,
    h.actual.1.trans g.actual.1.symm,h.actual.2.1.trans g.actual.2.1.symm,rfl,
    h.link.trans g.link.symm,(parse_inputs p h site).trans (parse_inputs q g other).symm⟩
  simp only [stack,Stack.child,Stack.body,same.sp]

#print axioms parse_inputs
#print axioms parse_pair

end Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages
