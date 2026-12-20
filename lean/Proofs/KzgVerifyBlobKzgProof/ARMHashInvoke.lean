import Proofs.KzgVerifyBlobKzgProof.ARMCalcRun
import Proofs.KzgVerifyBlobKzgProof.ARMHashCall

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


open Wrapper.Follow
variable {c : Calculation}

open Crypto.Kzg.Challenge.ARM64 (HashArgs BlobVerifierSite BlobRun trace_public SamePublic)
variable {img : Crypto.Kzg.Challenge.ARM64.Image}

variable (p : Entry l v base a) (h : CalcLaunch l v base fast a s .challenge) (site : BlobVerifierSite img (base + BitVec.ofInt 64 (delta .challenge)) s)

theorem CalcLaunch.hashArgs (h : CalcLaunch l v base fast a s .challenge) : HashArgs l (stack a) s :=
  ⟨h.sp,h.actual.2.1,h.actual.2.2.1,h.actual.1,h.actual.2.2.2⟩


noncomputable def hashCall :=
  h.hashArgs.invoke site p.inputs ⟨p.inputs.valid,h.step.room⟩
    (by change 512 ≤ 3952;decide) h.pc h.live h.header
    (h.step.trail.data p.inputs p.data.data)

theorem hash_input : (hashCall p h site).blob = v.blob ∧
    (hashCall p h site).commitment = v.commitment := ⟨rfl,rfl⟩

theorem hash_pair (q : Entry l v base b) (g : CalcLaunch l v base fast b t .challenge)
    (alt : BlobVerifierSite img (base + BitVec.ofInt 64 (delta .challenge)) t) (same : Same a b) :
    ∃ x y events, BlobRun (hashCall p h site) x events ∧
      BlobRun (hashCall q g alt) y events := by
  let u := hashCall p h site
  let z := hashCall q g alt
  have sp : (stack a).child = (stack b).child := by
    simp only [stack,Stack.child,Stack.body,same.sp]
  have eq : SamePublic u.project z.project :=
    ⟨h.sp.trans (sp.trans g.sp.symm),
      h.link.trans g.link.symm,
      h.actual.2.2.2.trans g.actual.2.2.2.symm,
      h.actual.2.1.trans g.actual.2.1.symm,
      h.actual.2.2.1.trans g.actual.2.2.1.symm,
      h.actual.1.trans g.actual.1.symm⟩

  obtain ⟨x,left,r⟩ := u.blob_run
  obtain ⟨y,right,f⟩ := z.blob_run
  have log := trace_public eq r.trace f.trace
  subst right
  exact ⟨x,y,left,r,f⟩

#print axioms CalcLaunch.hashArgs
#print axioms hash_input
#print axioms hash_pair

end Crypto.Kzg.VerifyBlobKzgProof.ARM64.Stages
