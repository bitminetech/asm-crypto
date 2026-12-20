import Proofs.BlsFastAggregateVerifyCached.Effect
import Proofs.BlsCoreVerifyPoint.Result
import Proofs.BlsG1Mul.Representation

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached

open Crypto.Baseline (Address Region)
open Crypto.BlsHashToG2Point (Input)
open Crypto.BlsMillerLoop (Stack)
open Crypto.BlsFastAggregateVerify (status required)
open Crypto.BlsCoreVerifyPoint (wire)
open Crypto.BlsG1Double (readPoint coordinates pointValue)
open EthLib.Cryptography.Bls (G1 Fp)
open EthLib.Cryptography.Bls.Signatures (DST)

variable {l : Layout} {k j : Stack} {msg : Input l.hash l.msg} {dst : Input l.hash DST}
  {m n o : Arm64.Memory} {keys : KeyTable} {old : Cache}

def Layout.expected (l : Layout) (k : Stack) (m : Arm64.Memory) :=
  result (l.table.keyAt m) l.table.indices l.table.count l.msg (wire (l.core k) m)
    l.scratch.bytes (m.read64 l.output)

def Layout.after (l : Layout) (m : Arm64.Memory) :=
  finalCache (l.table.keyAt m) l.table.indices l.table.count l.msg l.scratch.bytes (l.table.entryAt m)

structure Answer (l : Layout) (k : Stack) (m n : Arm64.Memory) (code : Address) : Prop where
  status : code = Crypto.BlsFastAggregateVerify.status l.msg l.scratch.bytes
  result : n.read64 l.output = l.expected k m
  slots : ∀ i, i < l.table.count → l.table.entryAt n i = l.after m i
  effect : Effect l k m n
  failure : code ≠ 0 → Frame k m n

theorem Layout.after_valid (v : ValidCache l.table.count (l.table.entryAt m)) :
    ValidCache l.table.count (l.after m) := by
  unfold Layout.after finalCache
  split
  · exact v
  · exact visit_valid v _ _

theorem Frame.short (h : Frame k m n) (v : Space l k msg dst) (bad : ¬l.fits) :
    Answer l k m n 1 := by
  have lt := Nat.lt_of_not_le bad
  refine ⟨?_,?_,?_,h.effect l,fun _ => h⟩
  · rw [status,if_pos lt]
  · rw [Layout.expected,result,if_pos lt]
    exact BlsPairingCheck.keep_word (fun p x => h.outside p (fun y => v.out p ⟨y,x⟩)) v.valid.output
  · intro i hi
    rw [Layout.after,finalCache,if_pos lt]
    exact v.valid.table.entry_eq hi fun p hit =>
      h.outside p (fun y => v.cache p ⟨y,v.valid.table.slot_inside hi p hit⟩)

theorem Effect.cache_kept (h : BlsCoreVerifyPoint.Effect (l.core k) j n o)
    (v : Space l k msg dst) (g : Nested k j) (i : Nat) (hi : i < l.table.count) :
    l.table.entryAt o i = l.table.entryAt n i := by
  apply v.valid.table.entry_eq hi
  intro p hit
  have c := v.valid.table.slot_inside hi p hit
  exact h.frame p (fun w => v.valid.cacheScratch p ⟨c,v.valid.inside p w⟩)
    (fun out => v.valid.cacheOut p ⟨c,out⟩) (fun x => v.cache p ⟨g.inside v.room p x,c⟩)

def accumulated (l : Layout) (m : Arm64.Memory) : Option (G1 Fp) :=
  aggregate (l.table.keyAt m) l.table.count G1.zero 0 l.table.indices

def traversed (l : Layout) (m : Arm64.Memory) :=
  visit (l.table.keyAt m) l.table.count l.table.indices (l.table.entryAt m)

theorem done (fit : l.fits) (e : Effect l k m n)
    (slots : ∀ i, i < l.table.count → l.table.entryAt n i = traversed l m i)
    (value : n.read64 l.output = if reference (l.table.keyAt m) l.table.indices l.table.count
        l.msg (wire (l.core k) m) then 1 else 0) : Answer l k m n 0 := by
  refine ⟨?_,?_,?_,e,fun h => False.elim (h rfl)⟩
  · rw [status,if_neg (Nat.not_lt_of_le fit)]
  · rw [Layout.expected,result,if_neg (Nat.not_lt_of_le fit)]
    exact value
  · rw [Layout.after,finalCache,if_neg (Nat.not_lt_of_le fit)]
    exact slots

theorem zero_answer (fit : l.fits) (e : Effect l k m n)
    (slots : ∀ i, i < l.table.count → l.table.entryAt n i = traversed l m i)
    (zero : n.read64 l.output = 0)
    (stop : ∀ p, accumulated l m = some p → p.isInfinity = true) :
    Answer l k m n 0 := by
  apply done fit e slots
  rw [zero]
  unfold accumulated at stop
  cases h : l.table.indices with
  | nil => rw [no_indices];rfl
  | cons i tail =>
    rw [h] at stop
    cases sum : aggregate (l.table.keyAt m) l.table.count G1.zero 0 (i :: tail) with
    | none => rw [failed sum];rfl
    | some q => rw [all_valid sum,if_pos (stop q sum)];rfl

theorem verified_answer (v : Space l k msg dst) (fit : l.fits) (e : Effect l k m n)
    (slots : ∀ i, i < l.table.count → l.table.entryAt n i = traversed l m i)
    (g : Nested k j) (child : BlsCoreVerifyPoint.Effect (l.core k) j n o)
    {q : G1 Fp} (ok : accumulated l m = some q) (finite : q.isInfinity = false)
    (point : pointValue n k.body = coordinates q)
    (check : BlsCoreVerifyPoint.Result (l.core k) (readPoint n k.body) (wire (l.core k) m) o) :
    Answer l k m o 0 := by
  apply done fit (e.trans (g.core_effect v.room child))
  · exact fun i hi => (Effect.cache_kept child v g i hi).trans (slots i hi)
  unfold accumulated at ok
  cases ix : l.table.indices with
  | nil =>
    rw [ix,empty] at ok
    obtain rfl := Option.some.inj ok
    contradiction
  | cons i tail =>
    rw [ix] at ok
    simp only [all_valid ok,finite,Bool.false_eq_true,if_false]
    change o.read64 l.output = BlsCoreVerifyPoint.verdict (BlsG1Double.decode (readPoint n k.body)) l.msg (wire (l.core k) m) at check
    rw [(BlsG1Mul.decoded_point point).2] at check
    exact check

#print axioms Layout.after_valid
#print axioms Frame.short
#print axioms Effect.cache_kept
#print axioms done
#print axioms zero_answer
#print axioms verified_answer

end Crypto.BlsFastAggregateVerifyCached
