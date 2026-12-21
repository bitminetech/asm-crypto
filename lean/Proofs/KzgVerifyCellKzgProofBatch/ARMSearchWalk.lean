import Proofs.KzgVerifyCellKzgProofBatch.ARMSearchTable

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Search

open Blocks (Context Installed Path)
open EthLib.Cryptography.Kzg (KZGCommitment)
open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Block (out cursor row slot)

/-- The states at successive executions of the unsigned count test. -/
def seek (s : State) : Nat → State
  | 0 => s
  | n+1 => advanced (seek s n)

def Misses (c : Context) (keys : Array KZGCommitment) (key : KZGCommitment) (s : State) (n : Nat) :=
  ∀ i < n, Miss c keys key i (seek s i)

def searched (keys : Array KZGCommitment) (key : KZGCommitment) (s : State) :=
  resolved keys key (seek s (Lookup.position keys key))

structure Walk (c : Context) (keys : Array KZGCommitment) (key : KZGCommitment) (s : State) : Prop where
  before : Misses c keys key s (Lookup.position keys key)
  last : Resolve c keys key (seek s (Lookup.position keys key))

def cost (keys : Array KZGCommitment) (key : KZGCommitment) :=
  33 * Lookup.position keys key + finalLength keys key

variable {c : Context} {s t : State} {keys : Array KZGCommitment} {key : KZGCommitment} {n : Nat}

theorem Misses.paired (h : Misses c keys key s n) (g : Misses c keys key t n)
    (pub : Public keys s t) :
    Public keys (seek s n) (seek t n) ∧
      (∀ {u v xs}, Path c u xs s → Path c v xs t →
        ∃ log, Path c u log (seek s n) ∧ Path c v log (seek t n) ∧
          log.length = xs.length + 33 * n) := by
  induction n with
  | zero =>
    refine ⟨pub,?_⟩
    intro u v xs l r
    exact ⟨xs,l,r,by simp⟩
  | succ n ih =>
    obtain ⟨p,prev⟩ := ih (fun i lt => h i (by omega)) (fun i lt => g i (by omega))
    have a := h n (Nat.lt_succ_self n)
    have b := g n (Nat.lt_succ_self n)
    refine ⟨p.advance a b,?_⟩
    intro u v xs l r
    obtain ⟨log,left,right,size⟩ := prev l r
    obtain ⟨tail,x,y,m⟩ := a.paired b p.stack (p.slots n) (p.pointers n a.lt) p.current
    exact ⟨_,left.append x,right.append y,by rw [List.length_append,size,m,Nat.mul_succ,Nat.add_assoc]⟩

theorem Walk.paired (h : Walk c keys key s) (g : Walk c keys key t) (pub : Public keys s t)
    {u v xs} (l : Path c u xs s) (r : Path c v xs t) :
    ∃ log, Path c u log (searched keys key s) ∧ Path c v log (searched keys key t) ∧
      log.length = xs.length + cost keys key := by
  obtain ⟨p,prev⟩ := h.before.paired g.before pub
  obtain ⟨log,left,right,size⟩ := prev l r
  obtain ⟨tail,x,y,m⟩ := h.last.paired g.last p.stack (p.slots _)
    (fun i _ lt => p.pointers i lt) p.current p.result
  exact ⟨_,left.append x,right.append y,by rw [List.length_append,size,m,cost,Nat.add_assoc]⟩

theorem Walk.bound (keys : Array KZGCommitment) (key : KZGCommitment) :
    cost keys key ≤ 33 * keys.size + 32 := by
  have le := Lookup.bound keys key
  unfold cost finalLength selectionLength
  split <;> omega

#print axioms Misses.paired
#print axioms Walk.paired
#print axioms Walk.bound
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Search
