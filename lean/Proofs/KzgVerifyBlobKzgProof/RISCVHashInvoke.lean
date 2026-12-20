import Proofs.KzgVerifyBlobKzgProof.RISCVCalcPair
import Proofs.KzgVerifyBlobKzgProof.RISCVHashLift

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


open Wrapper.Follow
variable {c : Calculation}

open Crypto.Kzg.Challenge.RISCV64 (HashArgs BlobVerifierSite BlobRun trace_public SamePublic)
variable {img : Crypto.Kzg.Challenge.RISCV64.Image}

open Crypto.BlsFp6Mul.RISCV64 (view restricted_read64 restricted_read8 view_mem)

noncomputable def hashView (img : Crypto.Kzg.Challenge.RISCV64.Image) (base : Addr) (s : CPU) :=
  view (Crypto.Kzg.Challenge.RISCV64.scope img (base + BitVec.ofInt 64 (delta .challenge)) s) s

variable (p : Entry l v base a) (h : CalcLaunch l v base a s .challenge) (site : BlobVerifierSite img (base + BitVec.ofInt 64 (delta .challenge)) (hashView img base s))

theorem CalcLaunch.hashArgs (h : CalcLaunch l v base a s .challenge) : HashArgs l (stack a) s :=
  ⟨h.sp,h.actual.2.1,h.actual.2.2.1,h.actual.1,h.actual.2.2.2⟩


theorem CalcLaunch.viewArgs (h : CalcLaunch l v base a s .challenge) (img : Crypto.Kzg.Challenge.RISCV64.Image) :
    HashArgs l (stack a) (hashView img base s) :=
  ⟨h.sp,h.actual.2.1,h.actual.2.2.1,h.actual.1,h.actual.2.2.2⟩

theorem CalcLaunch.viewHeader (h : CalcLaunch l v base a s .challenge) (img : Crypto.Kzg.Challenge.RISCV64.Image) :
    (hashView img base s).mem.read64 l.temp.base = 131240#64 := by
  rw [hashView,view_mem,restricted_read64]
  exact h.header

noncomputable def hashCall :=
  (h.viewArgs img).invoke site p.inputs ⟨p.inputs.valid,h.step.room⟩
    (by change 592 ≤ 4064;decide) h.pc (h.viewHeader img)
    (h.step.trail.data p.inputs p.data.data) (restricted_read8 _ _)

theorem hash_input : (hashCall p h site).blob = v.blob ∧
    (hashCall p h site).commitment = v.commitment := ⟨rfl,rfl⟩

theorem hash_pair (q : Entry l v base b) (g : CalcLaunch l v base b t .challenge)
    (alt : BlobVerifierSite img (base + BitVec.ofInt 64 (delta .challenge)) (hashView img base t)) (same : Same a b) :
    ∃ x y events, BlobRun (hashCall p h site) x events ∧
      BlobRun (hashCall q g alt) y events := by
  let u := hashCall p h site
  let z := hashCall q g alt
  have sp : (stack a).child = (stack b).child := by
    simp only [stack,Stack.child,Stack.body,same.sp]
  have eq : SamePublic u z :=
    ⟨h.pc.trans g.pc.symm,
      h.link.trans g.link.symm,
      h.sp.trans (sp.trans g.sp.symm),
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
#print axioms CalcLaunch.viewArgs
#print axioms CalcLaunch.viewHeader
#print axioms hash_input
#print axioms hash_pair

end Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Stages
