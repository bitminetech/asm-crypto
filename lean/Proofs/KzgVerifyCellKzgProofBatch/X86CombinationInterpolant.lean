import Proofs.KzgVerifyCellKzgProofBatch.X86CombinationThird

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

def thirdHeader (l : Layout) (v : Input) (a : Values) (_u : Cpu) : Header :=
  Linear.native .interpolant l v a.points.size

structure InterpolantPermit (c : Context) (rom : Rom) (l : Layout) (v : Input) (a : Values)
    (u s : Cpu) where
  rights : Grants c .interpolant s
  target : canonical (CellRoutine.target (call .interpolant) c.base) = true
  push : PermittedAccesses c.auth (args .interpolant s) (Calls.call (call .interpolant))
    (Calls.callPush (args .interpolant s))
  child : Child.Access rom c.auth c.adx (launch c .interpolant s) 64 (thirdHeader l v a u).size
  outside : ∀ q, ¬(stack u).full.Contains q → ¬(Linear.pool l v).Contains q →
    ¬(Linear.output .interpolant l v).Contains q → ¬child.auth.writable q
  saved : ∀ q, (stack u).localFrame.Contains q → ¬child.auth.writable q

variable {p : Prefix}

theorem InterpolantPermit.site (g : InterpolantPermit c rom l v a u s) (d : Integrate.Done c l v p a es u s)
    (key : s.regs.get .rbx = l.settings)
    (_ok : Values.Valid v cs es ps a) (data : Linear.Data .interpolant l v a (byteView s.mem)) :
    ∃ j : Site c rom .interpolant l v a (thirdHeader l v a u) u s, Frame j := by
  have setup := third d key data g.rights g.target g.push
  have eq : thirdHeader l v a u = header .interpolant l v a s := by
    rfl
  exact ⟨⟨setup,eq,g.child⟩,g.outside,g.saved⟩

theorem third_same (l : Layout) (v : Input) (a : Values) (_same : stack u = stack w) :
    thirdHeader l v a u = thirdHeader l v a w := by
  rfl

structure InterpolantCombined (c : Context) (rom : Rom) (l : Layout) (v : Input) (a : Values)
    (u s : Cpu) (front log : Events) (t : Cpu) where
  site : Site c rom .interpolant l v a (thirdHeader l v a u) u s
  frame : Frame site
  path : Path c s front (launch c .interpolant s)
  cost : front.length = steps .interpolant
  body : Child.Run site.child log t

theorem InterpolantPermit.pair (g : InterpolantPermit c rom l v a u s) (e : InterpolantPermit c rom l v a w t)
    (left : Integrate.Done c l v p a es u s) (right : Integrate.Done c l v p a es w t)
    (fst : s.regs.get .rbx = l.settings)
    (snd : t.regs.get .rbx = l.settings)
    (ok : Values.Valid v cs es ps a) (same : stack u = stack w)
    (one : Linear.Data .interpolant l v a (byteView s.mem)) (two : Linear.Data .interpolant l v a (byteView t.mem)) :
    ∃ front log m n, Nonempty (InterpolantCombined c rom l v a u s front log m) ∧
      Nonempty (InterpolantCombined c rom l v a w t front log n) := by
  obtain ⟨j,f⟩ := g.site left fst ok one
  have r := e.site right snd ok two
  have eq := third_same l v a same
  rw [← eq] at r
  obtain ⟨i,h⟩ := r
  obtain ⟨xs,log,m,n,first,second,len,body,other⟩ := j.paired i ok same
  refine ⟨xs,log,m,n,⟨⟨j,f,first,len,body⟩⟩,?_⟩
  have pack : ∃ z, z = thirdHeader l v a w ∧
      ∃ r : Site c rom .interpolant l v a z w t, Frame r ∧ Child.Run r.child log n :=
    ⟨_,eq,i,h,other⟩
  obtain ⟨_,rfl,r,frame,run⟩ := pack
  exact ⟨⟨r,frame,second,len,run⟩⟩

#print axioms InterpolantPermit.site
#print axioms third_same
#print axioms InterpolantPermit.pair
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Combination
