import Proofs.KzgVerifyBlobKzgProof.X86CalcPair
import Proofs.KzgVerifyBlobKzgProof.X86HashCall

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

variable {b : Cpu} {fast : Bool} {auth right : Authority}


open Wrapper.Follow
variable {c : Calculation}

open Crypto.Kzg.Challenge.X86_64 (HashArgs BlobVerifierSite BlobRun trace_public SamePublic)
variable {img : Crypto.Kzg.Challenge.X86_64.Image}
variable {child other : Authority}

variable (p : Entry l v base fast auth a) (h : CalcLaunch l v base fast a s .challenge) (site : BlobVerifierSite img (target .challenge fast base) s child) (df : s.flags.df = false)

theorem CalcLaunch.hashArgs (h : CalcLaunch l v base fast a s .challenge) : HashArgs l (stack a) s :=
  ⟨h.sp,h.actual.2.1,h.actual.2.2.1,h.actual.1,h.actual.2.2.2⟩


noncomputable def hashCall :=
  h.hashArgs.invoke site p.inputs ⟨p.inputs.valid,h.step.room⟩
    (by change 568 ≤ 3752;decide) h.pc h.live df h.header
    (h.step.trail.data p.inputs p.data.data)

theorem hash_input : (hashCall p h site df).blob = v.blob ∧
    (hashCall p h site df).commitment = v.commitment := ⟨rfl,rfl⟩

theorem hash_pair (q : Entry l v base fast right b) (g : CalcLaunch l v base fast b t .challenge)
    (alt : BlobVerifierSite img (target .challenge fast base) t other) (direction : t.flags.df = false) (same : Same a b) :
    ∃ x y events, BlobRun (hashCall p h site df) x events ∧
      BlobRun (hashCall q g alt direction) y events := by
  let u := hashCall p h site df
  let z := hashCall q g alt direction
  have sp : (stack a).child = (stack b).child := by
    simp only [stack,Stack.child,Stack.body,same.sp]
  have eq : SamePublic u z :=
    ⟨h.actual.2.2.2.trans g.actual.2.2.2.symm,
      h.actual.2.1.trans g.actual.2.1.symm,
      h.actual.2.2.1.trans g.actual.2.2.1.symm,
      h.actual.1.trans g.actual.1.symm,
      h.sp.trans (sp.trans g.sp.symm),
      h.link.trans g.link.symm⟩

  obtain ⟨x,left,r⟩ := u.blob_run
  obtain ⟨y,right,f⟩ := z.blob_run
  have log := trace_public eq r.trace f.trace
  subst right
  exact ⟨x,y,left,r,f⟩

#print axioms CalcLaunch.hashArgs
#print axioms hash_input
#print axioms hash_pair

end Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages
