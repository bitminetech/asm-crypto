import Proofs.KzgVerifyCellKzgProofBatch.ARMShiftTurn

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

open EthLib.Cryptography.Kzg (KZGCommitment CosetEvals KZGProof)
variable {cs : Array KZGCommitment} {es : Array CosetEvals} {ps : Array KZGProof}
  {first other : State} {prior log : Log}

attribute [local irreducible] args located advance tested

structure Done (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (u s : State) : Prop where
  pc : s.pc = c.base + 1096#64
  image : Installed c s
  bank : Clear.Bank l v p u s
  progress : Shifts.Progress l v y v.commitments.size s.mem
  live : s.status = .Running

theorem Cursor.done (h : Cursor c l v p y u i s) (endAt : i = v.commitments.size) :
    Done c l v p y u (tested s) := by
  subst i
  obtain ⟨keep,mem,pc,_⟩ := h.effect
  rw [if_neg (Nat.lt_irrefl _)] at pc
  refine ⟨pc,Blocks.sameImage h.image mem,h.bank.move keep ?_,?_,keep.2.2.2.2.2.2.2.2.2.trans h.live⟩
  · rw [mem];exact fun _ _ => rfl
  · rw [mem]; exact h.progress

def length (n : Nat) := n * cycleCost + 2

structure Loop (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (u first : State) (log : Log) (s : State) : Prop where
  done : Done c l v p y u s
  path : Path c first log s
  steps : log.length = length v.commitments.size
  keep : Arrays.Keep first s
  outside : BatchInverse.Outside (Shifts.area l v) first.mem s.mem

theorem Reach.finish (h : Reach c l v p y u first i s prior)
    (eq : i = v.commitments.size) (last : Path c s log (tested s))
    (size : log.length = 2) :
    Loop c l v p y u first (prior ++ log) (tested s) := by
  have effect := h.cursor.effect
  refine ⟨h.cursor.done eq,h.path.append last,?_,h.keep.trans effect.1,?_⟩
  · rw [List.length_append,h.length,eq,size]; rfl
  · rw [effect.2.1]; exact h.outside

private theorem finishPair (_a : Supply c l v p y u first) (_b : Supply c l v p y w other)
    (same : stack u = stack w) (h : Reach c l v p y u first i s prior)
    (g : Reach c l v p y w other i t prior) (eq : i = v.commitments.size) :
    ∃ log f z, Loop c l v p y u first log f ∧ Loop c l v p y w other log z := by
  obtain ⟨tail,l,r,n⟩ := h.cursor.pair g.cursor same
  exact ⟨_,_,_,h.finish eq l n,g.finish eq r n⟩

theorem Supply.complete (a : Supply c l v p y u first) (b : Supply c l v p y w other)
    (ok : Values.Valid v cs es ps y) (same : stack u = stack w) (fuel : Nat) (h : Reach c l v p y u first i s prior)
    (g : Reach c l v p y w other i t prior) (budget : v.commitments.size ≤ i+fuel) :
    ∃ log f z, Loop c l v p y u first log f ∧ Loop c l v p y w other log z := by
  induction fuel generalizing i s t prior with
  | zero =>
    exact finishPair a b same h g (Nat.le_antisymm h.cursor.progress.bound budget)
  | succ n ih =>
    by_cases lt : i < v.commitments.size
    · obtain ⟨_,_,_,left,right⟩ := a.step b ok same h g lt
      exact ih left right (by omega)
    · exact finishPair a b same h g (Nat.le_antisymm h.cursor.progress.bound (Nat.le_of_not_lt lt))

theorem Supply.paired (a : Supply c l v p y u first) (b : Supply c l v p y w other)
    (ok : Values.Valid v cs es ps y) (same : stack u = stack w) (h : Cursor c l v p y u 0 first)
    (g : Cursor c l v p y w 0 other) :
    ∃ log f z, Loop c l v p y u first log f ∧ Loop c l v p y w other log z ∧
      log.length = length v.commitments.size ∧
      Done c l v p y u f ∧ Done c l v p y w z := by
  obtain ⟨es,f,z,l,r⟩ := a.complete b ok same v.commitments.size (.start h) (.start g) (by omega)
  exact ⟨es,f,z,l,r,l.steps,l.done,r.done⟩


#print axioms Cursor.done
#print axioms Reach.finish
#print axioms Supply.complete
#print axioms Supply.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Shift
