import Proofs.BlsPairingCheck.Access

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsPairingCheck

open EthLib.Cryptography.Bls (Fp Fp2 Fp12 G1 G2 blsX millerLoop pairFactor pairingCheck finalExponentiation)
open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.BlsMillerLoop (Within Unchanged Pairs Acc Stack aligned_plus)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

open Crypto.BlsMillerLoop (record source table row_inside source_inside addr)
open Crypto.BlsFp12Mul (values element)
open Crypto.BlsFp12CyclotomicPow (oneValue)

/-- The affine workers may update the new slot and their own stack.
Previously enqueued entries are outside this footprint. -/
def Packed (l : Layout) (s : Region) (k : Nat) (m n : Arm64.Memory) :=
  ∀ p, ¬(record (l.row k)).Contains p → ¬s.Contains p → n.cells p = m.cells p

structure Scan (l : Layout) (answer : Bool) (xs : List Pair)
    (m : Arm64.Memory) (a : Fp12) (ys : List BlsMillerLoop.Pair) : Prop where
  balance : Balance answer a ys xs
  acc : Acc m l.work a
  entries : Pairs m l.queue ys

variable {l : Layout} {s : Region} {m n : Arm64.Memory} {k : Nat} {a : Fp12} {answer : Bool}
  {xs : List Pair} {x : Pair} {ys : List BlsMillerLoop.Pair}

theorem Packed.keeps (h : Packed l s k m n) (v : Frame l s) (room : k < 4) : Keeps l s m n :=
  fun p no => h p (fun a => no (.inl (v.row_in room p a))) (fun hit => no (.inr hit))

theorem Packed.acc (h : Packed l s k m n) (v : Frame l s) (room : k < 4) :
    Unchanged m n (record l.work) := by
  intro p hit
  apply h p
  · intro row
    exact v.acc_before 1152 (576*4) (by decide) (by decide) (by decide) p
      ⟨hit,row_inside (v.queue (Nat.le_refl 4)) room row⟩
  · exact fun a => v.scratchStack p ⟨a,l.acc_in p hit⟩

theorem Packed.entries (h : Packed l s k m n) (v : Frame l s) (room : k < 4) :
    Unchanged m n (table l.queue k) := by
  intro p hit
  exact h p (fun row => v.before_row room p ⟨hit,row⟩)
    (fun a => v.scratchStack p ⟨a,v.queue_in (Nat.le_of_lt room) p hit⟩)

theorem Scan.start (xs : List Pair) (one : values m l.work = oneValue) :
    Scan l (reference xs) xs m Fp12.one [] :=
  ⟨initial xs,Acc.one one,fun i hi => by simp at hi⟩

theorem Scan.skip (h : Scan l answer (x :: xs) m a ys) (skip : x.skip = true) :
    Scan l answer xs m a ys :=
  ⟨h.balance.omit_pair skip,h.acc,h.entries⟩

theorem Scan.extend (h : Scan l answer (x :: xs) m a ys) (v : Frame l s)
    (finite : x.skip = false) (room : ys.length < 4) (written : Packed l s ys.length m n)
    (p : G1Result n (l.row ys.length) x) (q : G2Result n (l.row ys.length) x) :
    ∃ y, Prepared x y ∧ Scan l answer xs n a (ys ++ [y]) := by
  have bound := v.queue h.balance.size
  have present := h.entries.keep (n := n) bound (fun i hi =>
    (written.entries v room).sub (fun _ hit => row_inside bound hi (source_inside hit)))
  obtain ⟨y,prep,entries⟩ := append_entry present finite p q
  exact ⟨y,prep,h.balance.enqueue room prep,h.acc.keep v.acc (written.acc v room),entries⟩

theorem Scan.miller (h : Scan l answer xs m a ys) :
    BlsMillerLoop.AtEntry (l.loop ys.length) m ys := ⟨rfl,h.entries⟩

theorem Scan.commit (h : Scan l answer xs m a ys) {t u w : Arm64.Memory}
    (miller : Acc n l.temp (BlsMillerLoop.reference ys))
    (conj : values t l.queue = BlsFp12Conjugate.ethlibReference (element n l.temp))
    (v : Frame l s) (acc : Unchanged m t (record l.work))
    (mul : values u l.temp = BlsFp12Mul.reference (element t l.work) (element t l.queue))
    (copy : BlsMiller.Copied u w l.temp l.work 72) :
    Scan l answer xs w (flush a ys) [] :=
  ⟨h.balance.commit,group miller conj (h.acc.keep v.acc acc) mul copy,fun _ hi => by simp at hi⟩

theorem Scan.done (h : Scan l answer [] m a [])
    (r : values n l.temp = BlsFinalExponentiation.reference (element m l.work)) :
    values n l.temp = oneValue ↔ answer = true :=
  finished h.balance h.acc r

#print axioms Packed.keeps
#print axioms Packed.acc
#print axioms Packed.entries
#print axioms Scan.start
#print axioms Scan.skip
#print axioms Scan.extend
#print axioms Scan.miller
#print axioms Scan.commit
#print axioms Scan.done

end Crypto.BlsPairingCheck
