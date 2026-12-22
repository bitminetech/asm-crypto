import Proofs.P256Sign.Serialize
import Proofs.ModularAdd.ARMMemory

namespace Crypto.P256.Sign
open Arm64 (Memory)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PublicKey (orderWords orderWords_value)
open EthLib.Cryptography.Rfc6979 (int2octets)

set_option maxRecDepth 13000
set_option maxHeartbeats 2500000

def Clear (src dst : BitVec 64) :=
  ∀ i : Fin 32, 32 ≤ (src + BitVec.ofNat 64 i.val - dst).toNat

theorem Emitted.unchanged {m t : Memory} {p q : BitVec 64} {x : Words}
    (e : Emitted m t p x) (h : Clear q p) : readLimbs t q = readLimbs m q := by
  have eq (j : Nat) (hj : j < 4) :
      t.read64 (q + BitVec.ofNat 64 (8*j)) = m.read64 (q + BitVec.ofNat 64 (8*j)) := by
    apply read64_eq_of_cells
    intro i
    apply e.outside
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact h ⟨_,by have := i.isLt; omega⟩
  have first : t.read64 q = m.read64 q := by simpa using eq 0 (by decide)
  unfold readLimbs
  rw [first,eq 1 (by decide),eq 2 (by decide),eq 3 (by decide)]

def Published (m u : Memory) (p : BitVec 64) (x y : Words) : Prop :=
  ∃ t, Emitted m t p x ∧ Emitted t u (p + 32#64) y

structure Delivered (m u : Memory) (p status : BitVec 64) (r : Result) : Prop where
  code : status = BitVec.ofNat 64 r.status
  rejected : r.output = none → u = m
  length : ∀ a, r.output = some a → a.size = 64
  byte : ∀ a, r.output = some a → ∀ i : Fin a.size,
    u.read8 (p + BitVec.ofNat 64 i.val) = (a[i.val]).toBitVec
  outside : ∀ q, 64 ≤ (q - p).toNat → u.cells q = m.cells q
  perm : ∀ q, u.perm q = m.perm q

theorem publication {m u : Memory} {p : BitVec 64} {x y : Words}
    (a : Slots) (ha : a.Bounded) (rx : x.value = a.x.toNat) (rs : y.value = a.s.toNat)
    (full : a.full = true) (w : Published m u p (reduceOrder x) y) :
    Delivered m u p 0 (finish a.value) := by
  obtain ⟨t,f,g⟩ := w
  obtain ⟨code,out⟩ := exit_result a ha x y rx rs
  simp only [full,if_true] at code out
  refine ⟨by rw [code]; rfl,by simp [out],?_,?_,signature_outside f g,
    fun q => (g.perm q).trans (f.perm q)⟩
  · intro b hb
    rw [out,Option.some.injEq] at hb
    subst b
    simp [int2octets]
  · intro b hb i
    rw [out,Option.some.injEq] at hb
    subst b
    exact signature_byte f g ⟨i.val,by have := i.isLt; simpa [int2octets] using this⟩

theorem no_publication {m : Memory} {p : BitVec 64} (x y : Words) (a : Slots)
    (ha : a.Bounded) (rx : x.value = a.x.toNat) (rs : y.value = a.s.toNat)
    (fail : a.full ≠ true) : Delivered m m p 22#64 (finish a.value) := by
  obtain ⟨code,out⟩ := exit_result a ha x y rx rs
  simp only [if_neg fail] at code out
  exact ⟨by rw [code],fun _ => rfl,by simp [out],by simp [out],fun _ _ => rfl,fun _ => rfl⟩

end Crypto.P256.Sign
