import Proofs.KzgVerifyCellKzgProofBatch.X86ShiftWrite

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Shift
open Blocks (Context Installed)
open X86
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.ChaCha20.X86_64 (execute)

open Table (Prefix)
open Crypto.Reference.KzgCellIndices (indexValue)

open Crypto.HMACSHA256.X86_64 (rangeEvents)

variable {c : Context} {l : Layout} {v : Input} {u w s t : Cpu} {y : Values} {p : Prefix} {i : Nat}

open Crypto.Baseline (Address)
open Crypto.BlsMillerLoop (Stack)
open EthLib.Cryptography.Kzg (KZGCommitment CosetEvals KZGProof)
abbrev Log := Expansion.Log

def cycleCost : Nat := 18

structure Reach (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (u first : Cpu) (i : Nat) (s : Cpu) (log : Log) : Prop where
  cursor : Cursor c l v p y u i s
  path : Path c first log s
  length : log.length = i * cycleCost
  keep : Arrays.Keep first s
  outside : BatchInverse.Outside (Shifts.area l v) (byteView first.mem) (byteView s.mem)

variable {first other z : Cpu} {prior pre body tail : Log}
  {cs : Array KZGCommitment} {es : Array CosetEvals} {ps : Array KZGProof}

attribute [local irreducible] args located advance tested

theorem Reach.start (h : Cursor c l v p y u 0 first) : Reach c l v p y u first 0 first [] :=
  ⟨h,.nil _,by simp,by simp [Arrays.Keep],fun _ _ => rfl⟩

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
    (u first : Cpu) : Prop where
  entry : ∀ {i s prior}, Reach c l v p y u first i s prior → i < v.commitments.size →
    Visit c l v p y u i s ∧ Grant c (args (located s))
  test : ∀ {i s prior}, Reach c l v p y u first i s prior → Test c s
  canonicalLoop : canonical (c.base + 1231#64) = true
  back : ∀ {i s prior log z}, Reach c l v p y u first i s prior →
    ∀ a : Visit c l v p y u i s, Copied a log z → Grants c .back z

theorem Supply.step (a : Supply c l v p y u first) (b : Supply c l v p y w other)
    (ok : Values.Valid v cs es ps y) (same : stack u = stack w)
    (h : Reach c l v p y u first i s prior) (g : Reach c l v p y w other i t prior)
    (lt : i < v.commitments.size) :
    ∃ log m n, Reach c l v p y u first (i+1) m log ∧ Reach c l v p y w other (i+1) n log := by
  obtain ⟨l,la⟩ := a.entry h lt
  obtain ⟨r,ra⟩ := b.entry g lt
  obtain ⟨pre,lp,rp,n⟩ := l.paired r same
  have eq : l.fetch.index = r.fetch.index := rfl
  have right := r.atCopy
  rw [← eq] at right
  obtain ⟨body,m,k,lc,rc⟩ := l.atCopy.pair right la ra
  have copied : Copied r body k := by unfold Copied; rw [← eq]; exact rc
  have lb := l.back lc ok a.canonicalLoop (a.back h l lc)
  have rb := r.back copied ok b.canonicalLoop (b.back g r copied)
  obtain ⟨tail,leftPath,rightPath,len⟩ := lb.pair rb same
  exact ⟨_,_,_,h.step l lp lc lb leftPath n len,g.step r rp copied rb rightPath n len⟩

#print axioms Reach.start
#print axioms Reach.step
#print axioms Supply.step
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Shift
