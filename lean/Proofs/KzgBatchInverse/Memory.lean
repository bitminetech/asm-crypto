import Proofs.KzgBatchInverse.Sweep
import Proofs.KzgBatchInverse.Stack
import Proofs.BlsG1Neg.CopyMemory

namespace Crypto.Kzg.BatchInverse
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs wordAt)
open Crypto.BlsG1Neg (copiedMemory copied_words_memory)
open Crypto.Kzg.FrInverse (encodeValue)
open EthLib.Cryptography.Bls (Fr)

def Outside (a : Region) (m n : Arm64.Memory) : Prop :=
  ∀ p, ¬a.Contains p → n.cells p = m.cells p

structure Stored (a : Region) (m n : Arm64.Memory) (v : Nat) : Prop where
  frame : Outside a m n
  result : residue n a.base = v

variable {m n k : Arm64.Memory} {a b : Region} {r : Request} {f : Stack} {i : Nat} {v : Nat}

theorem Outside.trans (h : Outside a m n) (g : Outside a n k) : Outside a m k :=
  fun p hp => (g p hp).trans (h p hp)

theorem Outside.widen (h : Outside a m n) (incl : ∀ p, a.Contains p → b.Contains p) : Outside b m n :=
  fun p hp => h p (mt (incl p) hp)

theorem Outside.other (h : Outside a m n) (ok : b.Valid) (width : b.bytes = 32) (sep : a.Disjoint b) :
    residue n b.base = residue m b.base :=
  scalar_same ok width (fun p hp => h p (fun hit => sep p ⟨hit,hp⟩))

theorem write_block (m : Arm64.Memory) (a : Region) (ok : a.Valid) (width : a.bytes = 32)
    (w : Nat → Address) :
    Stored a m (writeWords m a.base w 4) (Words.value ⟨w 0,w 1,w 2,w 3⟩) := by
  constructor
  · intro p hp
    have delta := caller_outside_delta a ok p hp
    exact writeWords_outside _ _ _ 4 p (by omega)
  · have limb (i : Fin 4) := writeWords_word m a.base w 4 i.val i.isLt (by decide)
    have a0 := limb 0
    have a1 := limb 1
    have a2 := limb 2
    have a3 := limb 3
    have z : readLimbs (writeWords m a.base w 4) a.base = ⟨w 0,w 1,w 2,w 3⟩ := by
      simp [readLimbs] at a0 a1 a2 a3 ⊢
      exact ⟨a0,a1,a2,a3⟩
    exact congrArg Words.value z

theorem stored_limbs (m : Arm64.Memory) (a : Region) (ok : a.Valid) (width : a.bytes = 32)
    (w : Words) : Stored a m (writeLimbs m a.base w) w.value :=
  write_block m a ok width (wordAt w)

theorem stored_copy (m : Arm64.Memory) (a : Region) (ok : a.Valid) (width : a.bytes = 32)
    (src : Address) :
    Stored a m (writeWords m a.base (fun i => m.read64 (src + BitVec.ofNat 64 (8 * i))) 4)
      (residue m src) := by
  have h := write_block m a ok width (fun i => m.read64 (src + BitVec.ofNat 64 (8 * i)))
  simpa [residue,readLimbs] using h

theorem stored_zero (m : Arm64.Memory) (a : Region) (ok : a.Valid) (width : a.bytes = 32) :
    Stored a m (writeWords m a.base (fun _ => 0) 4) (encodeValue (0 : Fr)) := by
  rw [encode_zero]
  exact write_block m a ok width (fun _ => 0)

def Apart (r : Request) (area : Region) :=
  r.dest.Disjoint area ∧ ∀ p, r.shared p → ¬area.Contains p

theorem Outside.stable (h : Outside a m n) (away : ∀ p, r.shared p → ¬a.Contains p) :
    Stable r m n := fun p hp => h p (away p hp)

theorem Outside.before (h : Outside a m n) (v : r.Valid) (apart : r.dest.Disjoint a) (le : i ≤ r.count) :
    Earlier r i m n := by
  intro j hj
  have active := lt_of_lt_of_le hj le
  exact scalar_same (v.dst active) rfl (fun p hp => h p (fun hit => apart p ⟨v.writes active p hp,hit⟩))

theorem Stored.output (h : Stored (slot r.dest i) m n v) (valid : r.Valid) (hi : i < r.count) :
    Stable r m n ∧ Earlier r i m n ∧ Outside r.dest m n := by
  have frame := h.frame.widen (valid.writes hi)
  exact ⟨frame.stable valid.separate,Earlier.step valid hi (fun p _ => h.frame p),frame⟩

def Stack.product (f : Stack) : Region := ⟨f.low,32⟩
def Stack.inverse (f : Stack) : Region := ⟨f.low+32#64,32⟩

theorem Stack.Good.blocks (h : f.Good) :
    f.product.Valid ∧ f.inverse.Valid ∧ f.product.Disjoint f.inverse ∧
    (∀ p, f.product.Contains p → f.area.Contains p) ∧ (∀ p, f.inverse.Contains p → f.area.Contains p) ∧
    f.product.Disjoint f.savedArea ∧ f.inverse.Disjoint f.savedArea := by
  have p : f.product = f.part (f.child+0) 32 := by simpa [Stack.product] using (f.base 0 32).symm
  have q : f.inverse = f.part (f.child+32) 32 := (f.base 32 32).symm
  rw [p,q]
  have := h.fits
  refine ⟨h.extent _ _ ?_,h.extent _ _ ?_,h.separate _ _ _ _ ?_ ?_,h.inside _ _ ?_,h.inside _ _ ?_,
    h.separate _ _ _ _ ?_ ?_,h.separate _ _ _ _ ?_ ?_⟩
  all_goals try unfold Stack.bytes
  all_goals omega

end Crypto.Kzg.BatchInverse
