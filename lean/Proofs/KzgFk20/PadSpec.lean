import Proofs.KzgFk20.Padding
import Proofs.KzgFk20.Address

set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Crypto.Kzg.Fk20

open Crypto.Baseline (Address Region)
open Crypto.Kzg.G1Fft (wordAt wordAt_next)
open Crypto.BlsG1Mul.Standard.RISCV64 (infinityWord)
open Crypto.HMACSHA256.ARM64 (writeWords_perm)

structure Pad where
  mem : Arm64.Memory
  src : Address
  dest : Address
  srcValid : (Region.mk src 48).Valid
  destValid : (Region.mk dest 144).Valid
  apart : (Region.mk src 48).Disjoint ⟨dest,144⟩
  one : One mem src

namespace Pad
variable {c : Pad} {i j : Nat} {m : Arm64.Memory}

def after (c : Pad) (n : Nat) := padMemory c.mem c.dest n
def source (c : Pad) (j : Nat) := wordAt c.src j
def target (c : Pad) (j : Nat) := wordAt c.dest j

theorem src_next (c : Pad) (j : Nat) : c.source j + 8#64 = c.source (j+1) := (wordAt_next _ _).symm
theorem dst_next (c : Pad) (j : Nat) : c.target j + 8#64 = c.target (j+1) := (wordAt_next _ _).symm

theorem source_eq (c : Pad) (n : Nat) (hn : n ≤ 18) (j : Nat) (hj : j < 6) :
    (c.after n).read64 (c.source j) = infinityWord j :=
  c.one.padding c.srcValid c.destValid rfl c.apart hn j hj

theorem store (c : Pad) (i : Nat) : (c.after i).write64 (c.target i) (infinityWord i) = c.after (i+1) := rfl

theorem copy (c : Pad) (i j : Nat) (axis : i = 0 ∨ i = 6) (hj : j < 6) :
    (c.after (i+j)).write64 (c.target (i+j)) ((c.after (i+j)).read64 (c.source j)) =
      c.after (i+(j+1)) := by
  rw [c.source_eq _ (by omega) _ hj,← Nat.add_assoc,← c.store]
  rcases axis with rfl|rfl
  · rw [Nat.zero_add]
  · rw [second_axis hj]

theorem copyPair (c : Pad) (i j : Nat) (axis : i = 0 ∨ i = 6) (hj : j+1 < 6) :
    ((c.after (i+j)).write64 (c.target (i+j)) ((c.after (i+j)).read64 (c.source j))).write64
      (c.target (i+j) + 8#64) ((c.after (i+j)).read64 (c.source j + 8#64)) =
      c.after (i+(j+2)) := by
  rw [c.copy i j axis (by omega),c.dst_next,c.src_next,Nat.add_assoc i j 1,
    c.source_eq (i+j) (by omega) _ hj,← c.source_eq (i+(j+1)) (by omega) (j+1) hj]
  exact c.copy i (j+1) axis hj

theorem clear (c : Pad) (j : Nat) :
    (c.after (12+j)).write64 (c.target (12+j)) 0#64 = c.after (12+(j+1)) := by
  rw [← Nat.add_assoc,← c.store,third_axis]

theorem clearPair (c : Pad) (j : Nat) :
    ((c.after (12+j)).write64 (c.target (12+j)) 0#64).write64
      (c.target (12+j)+8#64) 0#64 = c.after (12+(j+2)) := by
  rw [c.clear,c.dst_next,Nat.add_assoc,c.clear]

theorem perm (c : Pad) (j : Nat) (p : Address) : (c.after j).perm p = c.mem.perm p :=
  writeWords_perm _ _ _ _ _

structure Rights (c : Pad) : Prop where
  read : ∀ j, j < 6 → c.mem.canRead (c.source j) 8 = true
  write : ∀ j, j < 18 → c.mem.canWrite (c.target j) 8 = true

theorem Rights.afterWrite (h : c.Rights) (n j : Nat) (hj : j < 18) :
    (c.after n).canWrite (c.target j) 8 = true :=
  (BatchInverse.write_of_perm (c.perm n) _ _).trans (h.write j hj)

theorem Rights.afterRead (h : c.Rights) (n j : Nat) (hj : j < 6) :
    (c.after n).canRead (c.source j) 8 = true := by
  exact Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ _ _ _ (h.read j hj)

#print axioms copyPair
end Pad
end Crypto.Kzg.Fk20
