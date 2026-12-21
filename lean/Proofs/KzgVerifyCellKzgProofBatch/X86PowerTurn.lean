import Proofs.KzgVerifyCellKzgProofBatch.X86PowerResume

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Powers
open Blocks (Context Installed)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.VerifyCellKzgProofBatch.Powers (Progress cell shifted previous field)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open EthLib.Cryptography.Bls (Fr)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

open Crypto.Kzg.FrMul.X86_64 (Invocation leftRegion rightRegion resultRegion stackRegion scratchRegion linkRegion)
open VerifyBlobKzgProofBatch.X86_64.WeightStage (MulAccess)
open VerifyBlobKzgProofBatch.X86_64.Multiply (Log Run out cost pair)
open VerifyBlobKzgProofBatch (power)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)

variable {u : Cpu} {c : Context} {l : Layout} {v : Input} {k : Stack} {p : Prefix} {x : Fr} {i : Nat} {s t : Cpu}

attribute [local irreducible] args tested launch result advance

def next (c : Context) (s : Cpu) := advance (result c s)
def cycleCost := 9 + cost + 2

structure Turn (c : Context) (l : Layout) (v : Input) (u : Cpu) (p : Prefix)
    (x : Fr) (i : Nat) (s : Cpu) (pre body post : Log) : Prop where
  site : Site c l v u p x i s
  head : Path c s pre (launch c s)
  mul : Run site.child body
  back : Back c l v (stack u) p x (i+1) (result c s)
  tail : Path c (result c s) post (next c s)
  size : pre.length + body.length + post.length = cycleCost

variable {w : Cpu} {pre body post : Log}

theorem Turn.cursor (a : Turn c l v u p x i s pre body post) :
    Cursor c l v (stack u) p x (i+1+1) (next c s) := a.back.next

theorem Turn.keep (a : Turn c l v u p x i s pre body post) :
    Arrays.Keep s (next c s) :=
  (a.site.saved a.mul).1.trans a.back.effect.2.1

theorem Turn.outside (a : Turn c l v u p x i s pre body post)
    (q : Address) (stackFree : ¬(stack u).full.Contains q) (free : ¬(cell l v (i+1)).Contains q) :
    (byteView (next c s).mem).cells q = (byteView s.mem).cells q := by
  rw [next,a.back.effect.2.2.1,Crypto.X86_64.byteView_write64,Rows.addr,a.back.bank.sp]
  exact (a.back.bank.room.localWrite _ 104#64 _ (by decide) q stackFree).trans
    (a.site.outside q free stackFree)

inductive Reach (c : Context) (l : Layout) (v : Input) (u : Cpu) (p : Prefix)
    (x : Fr) (first : Cpu) : Nat → Cpu → Log → Prop where
  | start (entry : Cursor c l v (stack u) p x 1 first) : Reach c l v u p x first 0 first []
  | step {i s prior head body tail} (before : Reach c l v u p x first i s prior)
      (turn : Turn c l v u p x i s head body tail) :
      Reach c l v u p x first (i+1) (next c s) (prior ++ head ++ body ++ tail)

variable {first other : Cpu} {prior : Log}

theorem Reach.cursor (h : Reach c l v u p x first i s prior) :
    Cursor c l v (stack u) p x (i+1) s := by
  cases h with
  | start entry => exact entry
  | step _ a => exact a.cursor

theorem Reach.length (h : Reach c l v u p x first i s prior) :
    prior.length = i * cycleCost := by
  induction h with
  | start => simp
  | step _ a ih =>
    simp only [List.length_append,ih,Nat.succ_mul]
    have eq := a.size
    omega

theorem Reach.keep (h : Reach c l v u p x first i s prior) : Arrays.Keep first s := by
  induction h with
  | start => simp [Arrays.Keep]
  | step _ a ih => exact ih.trans a.keep

theorem Reach.outside (h : Reach c l v u p x first i s prior) (q : Address)
    (stackFree : ¬(stack u).full.Contains q) (free : ¬(Columns.area l v 5).Contains q) :
    (byteView s.mem).cells q = (byteView first.mem).cells q := by
  induction h with
  | start => rfl
  | step _ a ih =>
    exact (a.outside q stackFree (fun bad => free
      ((Crypto.Kzg.VerifyCellKzgProofBatch.Powers.location a.site.visit.bank.room
        a.site.visit.lt).2.1 q bad))).trans ih

structure Supply (c : Context) (l : Layout) (v : Input) (u : Cpu) (p : Prefix)
    (x : Fr) (first : Cpu) : Prop where
  text : Separated c l v (stack u)
  entry : ∀ {i s prior}, Reach c l v u p x first i s prior → i+1 < v.commitments.size →
    Site c l v u p x i s
  test : ∀ {i s prior}, Reach c l v u p x first i s prior → Test c s
  target : X86.canonical (c.base + 876#64) = true
  rights : ∀ {i s prior es}, Reach c l v u p x first i s prior →
    (a : Site c l v u p x i s) → Run a.child es → Grants c .back (result c s)

theorem Supply.step (a : Supply c l v u p x first) (b : Supply c l v w p x other)
    (same : stack u = stack w) (h : Reach c l v u p x first i s prior)
    (g : Reach c l v w p x other i t prior) (lt : i+1 < v.commitments.size) :
    ∃ pre body post, Turn c l v u p x i s pre body post ∧ Turn c l v w p x i t pre body post := by
  have left := a.entry h lt
  have right := b.entry g lt
  have rg := right.visit
  rw [← same] at rg
  obtain ⟨head,lh,rh,len⟩ := left.visit.paired rg
  obtain ⟨body,lc,rc⟩ := left.paired right (congrArg Stack.body same)
  have la := left.back a.text lc a.target (a.rights h left lc)
  have ra := right.back b.text rc b.target (b.rights g right rc)
  have rb := ra
  rw [← same] at rb
  obtain ⟨tail,lt,rt,n⟩ := la.pair rb
  have size : head.length + body.length + tail.length = cycleCost := by
    rw [len,lc.length,n];rfl
  exact ⟨_,_,_,⟨left,lh,lc,la,lt,size⟩,⟨right,rh,rc,ra,rt,size⟩⟩

#print axioms Turn.cursor
#print axioms Turn.keep
#print axioms Turn.outside
#print axioms Reach.cursor
#print axioms Reach.length
#print axioms Reach.keep
#print axioms Reach.outside
#print axioms Supply.step
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Powers
