import Proofs.KzgQuotientInDomain.Child

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain
open Crypto.Baseline (Address Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Kzg.BatchInverse (Stack load_same Outside)

def Frozen (r : Request) (a : Region) := ∀ p, r.writable p → ¬a.Contains p

variable {r : Request} {f : Stack} {m n k : Arm64.Memory} {a : Region}

theorem Frozen.scratch (d : Frozen r a) : r.scratch.Disjoint a :=
  fun p h => d p (.inl h.1) h.2

theorem Frozen.dest (d : Frozen r a) : r.dest.Disjoint a :=
  fun p h => d p (.inr h.1) h.2

theorem Frozen.batch (d : Frozen r a) (v : r.Valid) (count : Address) :
    (batchCall r count).dest.Disjoint a :=
  fun p h => d p (.inl (v.inversePart p h.1)) h.2

theorem Frozen.output (d : Frozen r a) {w : Region} (disj : f.area.Disjoint a)
    (z : Output r f w) : w.Disjoint a := by
  intro p hit
  rcases z.writable p hit.1 with h | h
  · exact d p h hit.2
  · exact disj p ⟨h,hit.2⟩

theorem Unchanged.refl (r : Request) (f : Stack) (m : Arm64.Memory) : Unchanged r f m m :=
  fun _ _ _ => rfl

theorem Unchanged.trans (h : Unchanged r f m n) (g : Unchanged r f n k) : Unchanged r f m k :=
  fun p i j => (g p i j).trans (h p i j)

theorem Unchanged.stack (h : Outside f.area m n) : Unchanged r f m n := fun p hp _ => h p hp

theorem Unchanged.fixed (h : Unchanged r f m n) (stk : f.area.Disjoint a) (dst : Frozen r a)
    (p : Address) (inside : a.Contains p) : n.cells p = m.cells p :=
  h p (fun hp => stk p ⟨hp,inside⟩) (fun hp => dst p hp inside)

theorem Unchanged.byte (h : Unchanged r f m n) (valid : a.Valid)
    (stk : f.area.Disjoint a) (dst : Frozen r a) (off : Nat) (fits : off < a.bytes) :
    n.read8 (a.base + BitVec.ofNat 64 off) = m.read8 (a.base + BitVec.ofNat 64 off) :=
  read8_of_cell _ (h.fixed stk dst _ (caller_region_contains_offset _ valid _ fits))

theorem Unchanged.word (h : Unchanged r f m n) (valid : a.Valid)
    (stk : f.area.Disjoint a) (dst : Frozen r a) (off : Nat) (fits : off+8 ≤ a.bytes) :
    n.read64 (a.base + BitVec.ofNat 64 off) = m.read64 (a.base + BitVec.ofNat 64 off) :=
  load_same a valid off fits (h.fixed stk dst)

theorem Unchanged.limbs (h : Unchanged r f m n) (valid : a.Valid)
    (stk : f.area.Disjoint a) (dst : Frozen r a) (fits : 32 ≤ a.bytes) :
    readLimbs n a.base = readLimbs m a.base := by
  have low : n.read64 a.base = m.read64 a.base := by simpa using h.word valid stk dst 0 (by omega)
  unfold readLimbs
  rw [low,h.word valid stk dst 8 (by omega),h.word valid stk dst 16 (by omega),h.word valid stk dst 24 (by omega)]

end Crypto.Kzg.QuotientInDomain
