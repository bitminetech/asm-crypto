import Proofs.KzgVerifyCellKzgProofBatch.ARMCombinationFourth

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Combination
open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open VerifyBlobKzgProofBatch.ARM64.LinearArgs (Store store arrange prepared)
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64

variable {c : Context} {k : Linear} {s t : State} {v : Input} {l : Layout} {a : Values}

open Crypto.Kzg.G1Lincomb.ARM64 (Rom Events)
open Linear (Header)
open EthLib.Cryptography.Kzg (KZGCommitment CosetEvals KZGProof)

variable {rom : Rom} {u w : State} {z : Header} {log : Events}
    {cs : Array KZGCommitment} {es : Array CosetEvals} {ps : Array KZGProof}

attribute [local irreducible] args

open EthLib.Cryptography.Bls (Fr)
open Table (Prefix)

def fourthHeader (l : Layout) (v : Input) (a : Values) (_u : State) : Header :=
  Linear.native .scaled l v a.points.size

structure ScaledPermit (c : Context) (rom : Rom) (l : Layout) (v : Input) (a : Values)
    (u s : State) where
  read : Read .scaled s
  write : Store (runDecoded (fetch .scaled) s)
  child : Child.Access rom (launch c .scaled s) v.commitments.size (fourthHeader l v a u).size
  outside : ∀ q, ¬(stack u).full.Contains q → ¬(Linear.pool l v).Contains q →
    ¬(Linear.output .scaled l v).Contains q → ¬child.rights.exclusive q
  saved : ∀ q, (stack u).localFrame.Contains q → ¬child.rights.exclusive q

variable {p : Prefix}

theorem ScaledPermit.site (g : ScaledPermit c rom l v a u s) (d : Scale.Done c l v p a es u s)
    (_ok : Values.Valid v cs es ps a) (data : Linear.Data .scaled l v a s.mem) :
    ∃ j : Site c rom .scaled l v a (fourthHeader l v a u) u s, Frame j := by
  have setup := fourth d data g.read g.write
  have eq : fourthHeader l v a u = header .scaled l v a s := by
    rfl
  exact ⟨⟨setup,eq,g.child⟩,g.outside,g.saved⟩

theorem fourth_same (l : Layout) (v : Input) (a : Values) (_same : stack u = stack w) :
    fourthHeader l v a u = fourthHeader l v a w := by
  rfl

structure ScaledCombined (c : Context) (rom : Rom) (l : Layout) (v : Input) (a : Values)
    (u s : State) (front log : Events) (t : State) where
  site : Site c rom .scaled l v a (fourthHeader l v a u) u s
  frame : Frame site
  path : Path c s front (launch c .scaled s)
  cost : front.length = steps .scaled
  body : Child.Run site.child log t

theorem ScaledPermit.pair (g : ScaledPermit c rom l v a u s) (e : ScaledPermit c rom l v a w t)
    (left : Scale.Done c l v p a es u s) (right : Scale.Done c l v p a es w t)
    (ok : Values.Valid v cs es ps a) (same : stack u = stack w)
    (one : Linear.Data .scaled l v a s.mem) (two : Linear.Data .scaled l v a t.mem) :
    ∃ front log m n, Nonempty (ScaledCombined c rom l v a u s front log m) ∧
      Nonempty (ScaledCombined c rom l v a w t front log n) := by
  obtain ⟨j,f⟩ := g.site left ok one
  have r := e.site right ok two
  have eq := fourth_same l v a same
  rw [← eq] at r
  obtain ⟨i,h⟩ := r
  obtain ⟨xs,log,m,n,first,fourth,len,body,other⟩ := j.paired i ok same
  refine ⟨xs,log,m,n,⟨⟨j,f,first,len,body⟩⟩,?_⟩
  have pack : ∃ z, z = fourthHeader l v a w ∧
      ∃ r : Site c rom .scaled l v a z w t, Frame r ∧ Child.Run r.child log n :=
    ⟨_,eq,i,h,other⟩
  obtain ⟨_,rfl,r,frame,run⟩ := pack
  exact ⟨⟨r,frame,fourth,len,run⟩⟩

#print axioms ScaledPermit.site
#print axioms fourth_same
#print axioms ScaledPermit.pair
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Combination
