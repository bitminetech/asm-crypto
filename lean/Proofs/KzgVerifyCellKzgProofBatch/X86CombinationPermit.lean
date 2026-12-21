import Proofs.KzgVerifyCellKzgProofBatch.X86CombinationFrame

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Combination
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord leaWord load_word_effect lea_word_effect)
open Crypto.Kzg.Challenge.X86_64 (move_imm_d)
open VerifyBlobKzgProofBatch.X86_64.LinearArgs (store arrange prepared)
open Blocks (Context Installed)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

variable {c : Context} {k : Linear} {s t : Cpu} {v : Input} {l : Layout} {a : Values}

open Crypto.Kzg.G1Lincomb.X86_64 (Rom Events)
open Linear (Header)
open EthLib.Cryptography.Kzg (KZGCommitment CosetEvals KZGProof)

variable {rom : Rom} {u w : Cpu} {z : Header} {log : Events}
    {cs : Array KZGCommitment} {es : Array CosetEvals} {ps : Array KZGProof}

attribute [local irreducible] args

open EthLib.Cryptography.Bls (Fr)
open Table (Prefix)

def firstHeader (l : Layout) (v : Input) (a : Values) (_u : Cpu) : Header :=
  Linear.native .proofs l v a.points.size

structure Permit (c : Context) (rom : Rom) (l : Layout) (v : Input) (a : Values)
    (u s : Cpu) where
  rights : Grants c .proofs s
  target : canonical (CellRoutine.target (call .proofs) c.base) = true
  push : PermittedAccesses c.auth (args .proofs s) (Calls.call (call .proofs))
    (Calls.callPush (args .proofs s))
  child : Child.Access rom c.auth c.adx (launch c .proofs s) v.commitments.size (firstHeader l v a u).size
  outside : ∀ q, ¬(stack u).full.Contains q → ¬(Linear.pool l v).Contains q →
    ¬(Linear.output .proofs l v).Contains q → ¬child.auth.writable q
  saved : ∀ q, (stack u).localFrame.Contains q → ¬child.auth.writable q

variable {p : Prefix} {x : Fr}

theorem Permit.site (g : Permit c rom l v a u s) (d : Powers.Done c l v (stack u) p x s)
    (_ok : Values.Valid v cs es ps a) (data : Linear.Data .proofs l v a (byteView s.mem)) :
    ∃ j : Site c rom .proofs l v a (firstHeader l v a u) u s, Frame j := by
  have setup := first d data g.rights g.target g.push
  have eq : firstHeader l v a u = header .proofs l v a s := by
    rfl
  exact ⟨⟨setup,eq,g.child⟩,g.outside,g.saved⟩

theorem first_same (l : Layout) (v : Input) (a : Values) (_same : stack u = stack w) :
    firstHeader l v a u = firstHeader l v a w := by
  rfl

structure Combined (c : Context) (rom : Rom) (l : Layout) (v : Input) (a : Values)
    (u s : Cpu) (front log : Events) (t : Cpu) where
  site : Site c rom .proofs l v a (firstHeader l v a u) u s
  frame : Frame site
  path : Path c s front (launch c .proofs s)
  cost : front.length = steps .proofs
  body : Child.Run site.child log t

theorem Permit.pair (g : Permit c rom l v a u s) (e : Permit c rom l v a w t)
    (left : Powers.Done c l v (stack u) p x s) (right : Powers.Done c l v (stack w) p x t)
    (ok : Values.Valid v cs es ps a) (same : stack u = stack w)
    (one : Linear.Data .proofs l v a (byteView s.mem)) (two : Linear.Data .proofs l v a (byteView t.mem)) :
    ∃ front log m n, Nonempty (Combined c rom l v a u s front log m) ∧
      Nonempty (Combined c rom l v a w t front log n) := by
  obtain ⟨j,f⟩ := g.site left ok one
  have r := e.site right ok two
  have eq := first_same l v a same
  rw [← eq] at r
  obtain ⟨i,h⟩ := r
  obtain ⟨xs,log,m,n,first,second,len,body,other⟩ := j.paired i ok same
  refine ⟨xs,log,m,n,⟨⟨j,f,first,len,body⟩⟩,?_⟩
  have pack : ∃ z, z = firstHeader l v a w ∧
      ∃ r : Site c rom .proofs l v a z w t, Frame r ∧ Child.Run r.child log n :=
    ⟨_,eq,i,h,other⟩
  obtain ⟨_,rfl,r,frame,run⟩ := pack
  exact ⟨⟨r,frame,second,len,run⟩⟩

#print axioms Permit.site
#print axioms first_same
#print axioms Permit.pair
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Combination
