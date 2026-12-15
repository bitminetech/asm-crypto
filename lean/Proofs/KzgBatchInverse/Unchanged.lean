import Proofs.HMACSHA256.RISCV64ShaEntry
import Proofs.KzgBatchInverse.Operands

namespace Crypto.Kzg.BatchInverse

open Crypto.Baseline (Address Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)

/-- Stores by the wrapper and its callees are confined to its stack and destination. -/
def Unchanged (r : Request) (f : Stack) (m n : Arm64.Memory) : Prop :=
  ∀ p, ¬f.area.Contains p → ¬r.dest.Contains p → n.cells p = m.cells p

variable {r : Request} {f : Stack} {m n k : Arm64.Memory} {a : Region}

theorem Unchanged.refl (r : Request) (f : Stack) (m : Arm64.Memory) : Unchanged r f m m :=
  fun _ _ _ => rfl

theorem Unchanged.trans (h : Unchanged r f m n) (g : Unchanged r f n k) : Unchanged r f m k :=
  fun p i j => (g p i j).trans (h p i j)

theorem Unchanged.stack (h : Outside f.area m n) : Unchanged r f m n := fun p hp _ => h p hp

theorem Unchanged.output (h : Outside r.dest m n) : Unchanged r f m n := fun p _ hp => h p hp

theorem Unchanged.fixed (h : Unchanged r f m n) (stk : f.area.Disjoint a) (dst : r.dest.Disjoint a)
    (p : Address) (inside : a.Contains p) : n.cells p = m.cells p :=
  h p (fun hp => stk p ⟨hp,inside⟩) (fun hp => dst p ⟨hp,inside⟩)

theorem Unchanged.byte (h : Unchanged r f m n) (valid : a.Valid)
    (stk : f.area.Disjoint a) (dst : r.dest.Disjoint a) (off : Nat) (fits : off < a.bytes) :
    n.read8 (a.base + BitVec.ofNat 64 off) = m.read8 (a.base + BitVec.ofNat 64 off) :=
  read8_of_cell _ (h.fixed stk dst _ (caller_region_contains_offset _ valid _ fits))

theorem Unchanged.word (h : Unchanged r f m n) (valid : a.Valid)
    (stk : f.area.Disjoint a) (dst : r.dest.Disjoint a) (off : Nat) (fits : off+8 ≤ a.bytes) :
    n.read64 (a.base + BitVec.ofNat 64 off) = m.read64 (a.base + BitVec.ofNat 64 off) :=
  load_same a valid off fits (h.fixed stk dst)

theorem Unchanged.limbs (h : Unchanged r f m n) (valid : a.Valid)
    (stk : f.area.Disjoint a) (dst : r.dest.Disjoint a) (fits : 32 ≤ a.bytes) :
    readLimbs n a.base = readLimbs m a.base := by
  have low : n.read64 a.base = m.read64 a.base := by simpa using h.word valid stk dst 0 (by omega)
  unfold readLimbs
  rw [low,h.word valid stk dst 8 (by omega),h.word valid stk dst 16 (by omega),h.word valid stk dst 24 (by omega)]

theorem write_of_perm (h : ∀ p, n.perm p = m.perm p) (p : Address) (size : Nat) :
    n.canWrite p size = m.canWrite p size := by
  simp only [Arm64.Memory.canWrite,Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm h]

theorem exec_of_perm (h : ∀ p, n.perm p = m.perm p) (p : Address) (size : Nat) :
    n.canExec p size = m.canExec p size := by
  simp only [Arm64.Memory.canExec,Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm h]

end Crypto.Kzg.BatchInverse
