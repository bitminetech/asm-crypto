import Proofs.KzgVerifyCellKzgProofBatch.X86CombinationSecond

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

def secondHeader (l : Layout) (v : Input) (a : Values) (_u : Cpu) : Header :=
  Linear.native .commitments l v a.points.size

structure CommitmentPermit (c : Context) (rom : Rom) (l : Layout) (v : Input) (a : Values)
    (u s : Cpu) where
  rights : Grants c .commitments s
  target : canonical (CellRoutine.target (call .commitments) c.base) = true
  push : PermittedAccesses c.auth (args .commitments s) (Calls.call (call .commitments))
    (Calls.callPush (args .commitments s))
  child : Child.Access rom c.auth c.adx (launch c .commitments s) a.points.size (secondHeader l v a u).size
  outside : ∀ q, ¬(stack u).full.Contains q → ¬(Linear.pool l v).Contains q →
    ¬(Linear.output .commitments l v).Contains q → ¬child.auth.writable q
  saved : ∀ q, (stack u).localFrame.Contains q → ¬child.auth.writable q

variable {p : Prefix}

theorem CommitmentPermit.site (g : CommitmentPermit c rom l v a u s) (d : Sum.Done c l v p a u s)
    (_ok : Values.Valid v cs es ps a) (data : Linear.Data .commitments l v a (byteView s.mem)) :
    ∃ j : Site c rom .commitments l v a (secondHeader l v a u) u s, Frame j := by
  have setup := second d data g.rights g.target g.push
  have eq : secondHeader l v a u = header .commitments l v a s := by
    rfl
  exact ⟨⟨setup,eq,g.child⟩,g.outside,g.saved⟩

theorem second_same (l : Layout) (v : Input) (a : Values) (_same : stack u = stack w) :
    secondHeader l v a u = secondHeader l v a w := by
  rfl

structure CommitmentsCombined (c : Context) (rom : Rom) (l : Layout) (v : Input) (a : Values)
    (u s : Cpu) (front log : Events) (t : Cpu) where
  site : Site c rom .commitments l v a (secondHeader l v a u) u s
  frame : Frame site
  path : Path c s front (launch c .commitments s)
  cost : front.length = steps .commitments
  body : Child.Run site.child log t

theorem CommitmentPermit.pair (g : CommitmentPermit c rom l v a u s) (e : CommitmentPermit c rom l v a w t)
    (left : Sum.Done c l v p a u s) (right : Sum.Done c l v p a w t)
    (ok : Values.Valid v cs es ps a) (same : stack u = stack w)
    (one : Linear.Data .commitments l v a (byteView s.mem)) (two : Linear.Data .commitments l v a (byteView t.mem)) :
    ∃ front log m n, Nonempty (CommitmentsCombined c rom l v a u s front log m) ∧
      Nonempty (CommitmentsCombined c rom l v a w t front log n) := by
  obtain ⟨j,f⟩ := g.site left ok one
  have r := e.site right ok two
  have eq := second_same l v a same
  rw [← eq] at r
  obtain ⟨i,h⟩ := r
  obtain ⟨xs,log,m,n,first,second,len,body,other⟩ := j.paired i ok same
  refine ⟨xs,log,m,n,⟨⟨j,f,first,len,body⟩⟩,?_⟩
  have pack : ∃ z, z = secondHeader l v a w ∧
      ∃ r : Site c rom .commitments l v a z w t, Frame r ∧ Child.Run r.child log n :=
    ⟨_,eq,i,h,other⟩
  obtain ⟨_,rfl,r,frame,run⟩ := pack
  exact ⟨⟨r,frame,second,len,run⟩⟩

#print axioms CommitmentPermit.site
#print axioms second_same
#print axioms CommitmentPermit.pair
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Combination
