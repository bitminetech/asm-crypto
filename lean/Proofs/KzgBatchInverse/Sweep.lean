import Proofs.KzgBatchInverse.Request

namespace Crypto.Kzg.BatchInverse
open Crypto.Baseline (Address Region)
open Crypto.Kzg.FrInverse (encodeValue decodeValue)
open EthLib.Cryptography.Bls (Fr)

/-- The unprocessed suffix of the input on the way to the inversion. -/
structure Pending (r : Request) (m : Arm64.Memory) (i : Nat) (xs : List Fr) : Prop where
  extent : i + xs.length = r.count
  source : words r.source m i xs.length = xs.map encodeValue

/-- Prefix products in earlier slots must survive both passes over a suffix. -/
def Earlier (r : Request) (i : Nat) (m n : Arm64.Memory) :=
  ∀ j, j < i → residue n (slot r.dest j).base = residue m (slot r.dest j).base

def Stable (r : Request) (m n : Arm64.Memory) :=
  ∀ p, r.shared p → n.cells p = m.cells p

structure Completed (r : Request) (i : Nat) (xs : List Fr) (pre : Fr)
    (m n : Arm64.Memory) : Prop where
  stable : Stable r m n
  prior : Earlier r i m n
  result : words r.dest n i xs.length = (suffix pre xs).1.map encodeValue

variable {r : Request} {m n k u : Arm64.Memory} {i : Nat} {x pre : Fr} {xs : List Fr}

theorem Pending.begin (ok : r.Canonical m) : Pending r m 0 (r.values m) := by
  constructor
  · rw [Request.values_length,Nat.zero_add]
  · rw [Request.values_length,ok.encoded];rfl

theorem Pending.next (a : Pending r m i (x :: xs)) :
    i < r.count ∧ residue m (slot r.source i).base = encodeValue x ∧ Pending r m (i+1) xs := by
  have extent := a.extent
  rw [List.length_cons] at extent
  have h := a.source
  rw [List.length_cons,words,List.map_cons,List.cons.injEq] at h
  exact ⟨by omega,h.1,by omega,h.2⟩

theorem Stable.trans (a : Stable r m n) (b : Stable r n k) : Stable r m k :=
  fun p hp => (b p hp).trans (a p hp)

theorem Pending.transfer (a : Pending r m i xs) (v : r.Valid) (h : Stable r m n) : Pending r n i xs := by
  refine ⟨a.extent,?_⟩
  have bound := a.extent
  exact (words_same v.input i xs.length (by rw [bound];exact le_rfl)
    (fun j _ hj p hp => h p (v.reads (by omega) p hp))).trans a.source

theorem Earlier.trans (a : Earlier r i m n) (b : Earlier r i n k) : Earlier r i m k :=
  fun j hj => (b j hj).trans (a j hj)

theorem Earlier.drop (a : Earlier r (i+1) m n) : Earlier r i m n :=
  fun j hj => a j (by omega)

theorem Earlier.step (v : r.Valid) (hi : i < r.count)
    (held : ∀ p, r.dest.Contains p → ¬(slot r.dest i).Contains p → n.cells p = m.cells p) :
    Earlier r i m n := by
  intro j hj
  have active := lt_trans hj hi
  exact scalar_same (v.dst active) rfl (fun p hp => held p (v.writes active p hp)
    (fun hi' => v.order hj hi p ⟨hp,hi'⟩))

theorem Completed.empty (stable : Stable r m n) (prior : Earlier r i m n) :
    Completed r i [] pre m n := ⟨stable,prior,rfl⟩

theorem Completed.pop (v : r.Valid) (extent : i + (x :: xs).length = r.count)
    {arg : Fr} (before : Stable r m n) (prior : Earlier r i m n)
    (body : Completed r (i+1) xs arg n k) (after : Stable r k u)
    (held : ∀ p, r.dest.Contains p → ¬(slot r.dest i).Contains p → u.cells p = k.cells p)
    {y : Fr} (head : residue u (slot r.dest i).base = encodeValue y)
    (step : (suffix pre (x :: xs)).1 = y :: (suffix arg xs).1) :
    Completed r i (x :: xs) pre m u := by
  rw [List.length_cons] at extent
  have hi : i < r.count := by omega
  have tail := words_same (m := u) (n := k) v.output (i+1) xs.length
    (by change 32 * _ ≤ 32*r.count;omega) (fun j lo lt p hp =>
      held p (v.writes (by omega) p hp) (fun here => v.order (by omega) (show j < r.count by omega) p ⟨here,hp⟩))
  refine ⟨(before.trans body.stable).trans after,
    (prior.trans body.prior.drop).trans (Earlier.step v hi held),?_⟩
  rw [List.length_cons,words,head,tail,body.result,step,List.map_cons]

theorem Completed.finish (ok : r.Canonical m) (h : Completed r 0 (r.values m) Fr.one m n) :
    r.outputs n = reference (r.inputs m) := by
  have z := h.result
  rw [Request.values_length] at z
  exact z.trans ((start _).symm.trans (congrArg reference ok.encoded))

end Crypto.Kzg.BatchInverse
