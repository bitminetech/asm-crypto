import Proofs.KzgBatchInverse.Memory

namespace Crypto.Kzg.BatchInverse
open Crypto.Baseline (Address Region)
open Crypto.Kzg.FrInverse (encodeValue)
open EthLib.Cryptography.Bls (Fr)

def pushed (pre x : Fr) := if encodeValue x = 0 then pre else pre*x
def outputAt (pre x inv : Fr) := if encodeValue x = 0 then 0 else pre*inv
def accumulated (x inv : Fr) := if encodeValue x = 0 then inv else inv*x

theorem suffix_step (pre x : Fr) (xs : List Fr) :
    suffix pre (x::xs) = (outputAt pre x (suffix (pushed pre x) xs).2 ::
      (suffix (pushed pre x) xs).1, accumulated x (suffix (pushed pre x) xs).2) := by
  by_cases h : encodeValue x = 0
  · rw [skip _ _ _ h];simp only [outputAt,pushed,accumulated,if_pos h]
  · rw [multiply _ _ _ h];simp only [outputAt,pushed,accumulated,if_neg h]

structure Space (r : Request) (f : Stack) : Prop where
  valid : r.Valid
  good : f.Good
  apart : Apart r f.area

structure Advance (r : Request) (f : Stack) (i : Nat) (pre x : Fr) (m n : Arm64.Memory) : Prop where
  stable : Stable r m n
  prior : Earlier r i m n
  saved : residue n (slot r.dest i).base = encodeValue pre
  product : residue n f.product.base = encodeValue (pushed pre x)

structure Retreat (r : Request) (f : Stack) (i : Nat) (pre x inv : Fr) (m n : Arm64.Memory) : Prop where
  stable : Stable r m n
  other : ∀ p, r.dest.Contains p → ¬(slot r.dest i).Contains p → n.cells p = m.cells p
  head : residue n (slot r.dest i).base = encodeValue (outputAt pre x inv)
  inverse : residue n f.inverse.base = encodeValue (accumulated x inv)

structure Swept (r : Request) (f : Stack) (i : Nat) (xs : List Fr) (pre : Fr)
    (m n : Arm64.Memory) : Prop extends Completed r i xs pre m n where
  inverse : residue n f.inverse.base = encodeValue (suffix pre xs).2

variable {r : Request} {f : Stack} {i : Nat} {xs : List Fr} {pre x inv : Fr}
  {m n k u w : Arm64.Memory}

theorem Space.dst (h : Space r f) (hi : i < r.count) :
    (slot r.dest i).Disjoint f.area :=
  fun p hp => h.apart.1 p ⟨h.valid.writes hi p hp.1,hp.2⟩

theorem Space.src (h : Space r f) (hi : i < r.count) :
    (slot r.source i).Disjoint f.area :=
  fun p hp => h.apart.2 p (h.valid.reads hi p hp.1) hp.2

theorem Advance.ready (h : Advance r f i pre x m n) (v : r.Valid)
    (p : Pending r m i (x::xs)) : Pending r n (i+1) xs :=
  p.next.2.2.transfer v h.stable

theorem Advance.resume (h : Advance r f i pre x m n) (v : r.Valid)
    (p : Pending r m i (x::xs)) (body : Swept r f (i+1) xs (pushed pre x) n k) :
    residue k (slot r.dest i).base = encodeValue pre ∧ residue k (slot r.source i).base = encodeValue x := by
  refine ⟨(body.prior i (by omega)).trans h.saved,?_⟩
  have p' := p.transfer v (h.stable.trans body.stable)
  exact p'.next.2.1

theorem Swept.join (v : r.Valid) (p : Pending r m i (x::xs)) (h : Advance r f i pre x m n)
    (body : Swept r f (i+1) xs (pushed pre x) n k)
    (back : Retreat r f i pre x (suffix (pushed pre x) xs).2 k u) :
    Swept r f i (x::xs) pre m u := by
  constructor
  · exact Completed.pop v p.extent h.stable h.prior body.toCompleted back.stable back.other back.head
      (by rw [suffix_step])
  · rw [suffix_step];exact back.inverse

theorem Swept.base (a : Space r f) (p : Pending r m i []) (onlyStack : Outside f.area m n)
    (result : residue n f.inverse.base = encodeValue pre.inverse) :
    Swept r f i [] pre m n := by
  have le : i ≤ r.count := by have := p.extent;omega
  exact ⟨Completed.empty (onlyStack.stable a.apart.2) (onlyStack.before a.valid a.apart.1 le),result⟩

theorem Advance.build (a : Space r f) (hi : i < r.count)
    (store : Stored (slot r.dest i) m n (encodeValue pre))
    (localOnly : Outside f.area n k)
    (ready : residue k f.product.base = encodeValue (pushed pre x)) :
    Advance r f i pre x m k := by
  obtain ⟨stable,prior,_⟩ := store.output a.valid hi
  refine ⟨stable.trans (localOnly.stable a.apart.2),
    prior.trans (localOnly.before a.valid a.apart.1 hi.le),?_,ready⟩
  exact (localOnly.before a.valid a.apart.1 (show i+1 ≤ r.count by omega) i (by omega)).trans store.result

theorem Retreat.build (a : Space r f) (hi : i < r.count)
    (left : Outside f.area m n)
    (store : Stored (slot r.dest i) n k (encodeValue (outputAt pre x inv)))
    (right : Outside f.area k u)
    (ready : residue u f.inverse.base = encodeValue (accumulated x inv)) :
    Retreat r f i pre x inv m u := by
  refine ⟨(left.stable a.apart.2).trans (((store.output a.valid hi).1).trans
    (right.stable a.apart.2)),?_,?_,ready⟩
  · intro p hp away
    have notStack : ¬ f.area.Contains p := fun hit => a.apart.1 p ⟨hp,hit⟩
    rw [right p notStack,store.frame p away,left p notStack]
  · exact (right.before a.valid a.apart.1 (show i+1 ≤ r.count by omega) i (by omega)).trans store.result

end Crypto.Kzg.BatchInverse
