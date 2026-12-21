import Proofs.KzgVerifyCellKzgProofBatch.ARMShiftWrite

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Shift
open Blocks (Context Installed Path)
open Arm64 Crypto.ARM64.Imported

open Table (Prefix)
open Crypto.Reference.KzgCellIndices (indexValue)

open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {c : Context} {l : Layout} {v : Input} {u w s t : State} {y : Values} {p : Prefix} {i : Nat}

open Crypto.Baseline (Address)
open Crypto.BlsMillerLoop (Stack)
open EthLib.Cryptography.Kzg (KZGCommitment CosetEvals KZGProof)
abbrev Log := Expansion.Log

def cycleCost : Nat := 14

structure Reach (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (u first : State) (i : Nat) (s : State) (log : Log) : Prop where
  cursor : Cursor c l v p y u i s
  path : Path c first log s
  length : log.length = i * cycleCost
  keep : Arrays.Keep first s
  outside : BatchInverse.Outside (Shifts.area l v) first.mem s.mem

variable {first other z : State} {prior pre body tail : Log}
  {cs : Array KZGCommitment} {es : Array CosetEvals} {ps : Array KZGProof}

attribute [local irreducible] args located advance tested

theorem Reach.start (h : Cursor c l v p y u 0 first) : Reach c l v p y u first 0 first [] :=
  ⟨h,.nil _ h.live,by simp,by simp [Arrays.Keep],fun _ _ => rfl⟩

theorem Reach.step (h : Reach c l v p y u first i s prior)
    (a : Visit c l v p y u i s) (start : Path c s pre (args (located s)))
    (copy : Copied a body z) (back : Back c l v p y u i z) (last : Path c z tail (advance z))
    (n : pre.length = 8) (m : tail.length = 2) :
    Reach c l v p y u first (i+1) (advance z) (prior ++ pre ++ body ++ tail) := by
  obtain ⟨_,keep,mem,_⟩ := back.effect
  refine ⟨back.next,((h.path.append start).append copy.path).append last,?_,
    ((h.keep.trans a.ready.1).trans copy.keep).trans keep,?_⟩
  · simp only [List.length_append,n,m,copy.count,h.length,Nat.succ_mul,cycleCost]
  · rw [mem]
    exact h.outside.trans (a.frame copy)

structure Supply (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (u first : State) : Prop where
  entry : ∀ {i s prior}, Reach c l v p y u first i s prior → i < v.commitments.size →
    Visit c l v p y u i s ∧ Grant c (args (located s))

theorem Supply.step (a : Supply c l v p y u first) (b : Supply c l v p y w other)
    (ok : Values.Valid v cs es ps y) (same : stack u = stack w)
    (h : Reach c l v p y u first i s prior) (g : Reach c l v p y w other i t prior)
    (lt : i < v.commitments.size) :
    ∃ log m n, Reach c l v p y u first (i+1) m log ∧ Reach c l v p y w other (i+1) n log := by
  obtain ⟨l,la⟩ := a.entry h lt
  obtain ⟨r,ra⟩ := b.entry g lt
  obtain ⟨pre,lp,rp,n⟩ := l.paired r same
  have sp := l.fetch.bank.sp.trans ((congrArg Stack.body same).trans r.fetch.bank.sp.symm)
  have addr := l.ready.1.1.trans (sp.trans r.ready.1.1.symm)
  have eq : l.fetch.index = r.fetch.index := rfl
  have right := r.atCopy
  rw [← eq] at right
  obtain ⟨body,m,k,lc,rc⟩ := l.atCopy.pair right la ra addr
  have copied : Copied r body k := by unfold Copied; rw [← eq]; exact rc
  have lb := l.back lc ok
  have rb := r.back copied ok
  obtain ⟨tail,leftPath,rightPath,len⟩ := lb.pair rb same
  exact ⟨_,_,_,h.step l lp lc lb leftPath n len,g.step r rp copied rb rightPath n len⟩

#print axioms Reach.start
#print axioms Reach.step
#print axioms Supply.step
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Shift
