import Proofs.Secp256k1Sign.Pick
import Proofs.HMACSHA256.ARM64Memory

namespace Crypto.Secp256k1.Sign.Copy

open Arm64 (Memory)
open Crypto.ARM64.Imported (write64_cells_outside canRead_write64 canWrite_write64 address_delta)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word read64_eq_of_cells)

abbrev Addr := BitVec 64

def offset (i : Nat) : Addr := BitVec.ofNat 64 (8 * i)
def dest (sp : Addr) (i : Nat) := sp + 128#64 + offset i
def source (sp : Addr) (i : Nat) := sp + 712#64 + offset i
def index (forward : Bool) (n : Nat) := if forward then n else 7 - n

def word (m : Memory) (sp : Addr) (take : Bool) (i : Nat) :=
  m.read64 (if take then source sp i else dest sp i)

/-- x86 walks low to high. ARM64 and RISC-V walk high to low. -/
def written (m : Memory) (sp : Addr) (take forward : Bool) : Nat → Memory
  | 0 => m
  | n + 1 => (written m sp take forward n).write64 (dest sp (index forward n))
      (word m sp take (index forward n))

theorem index_bound (f : Bool) {n : Nat} (h : n < 8) : index f n < 8 := by
  unfold index
  split <;> omega

private theorem distinct (sp : Addr) (i j : Nat) (hi : i < 8) (hj : j < 8) (neq : i ≠ j)
    (b : Bool) (k : Fin 8) :
    8 ≤ (((if b then source sp i else dest sp i) + BitVec.ofNat 64 k.val) - dest sp j).toNat := by
  have cancel (a b : Addr) : sp + a - (sp + b) = a - b := by bv_omega
  have small := k.isLt
  cases b <;> simp only [source,dest,offset,Bool.false_eq_true,if_false,if_true,
    BitVec.add_assoc,cancel] <;>
    simp only [BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat] <;> omega

theorem fresh (m : Memory) (sp : Addr) (b f take : Bool) (n i : Nat)
    (hi : i < 8) (hn : n ≤ i) :
    word (written m sp take f n) sp b (index f i) = word m sp b (index f i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    refine Eq.trans ?_ (ih (by omega))
    unfold word
    rw [written]
    apply read64_eq_of_cells
    intro k
    apply write64_cells_outside
    apply distinct sp _ _ (index_bound f hi) (index_bound f (by omega)) _ b k
    unfold index
    split <;> omega

theorem next (m : Memory) (sp : Addr) (take f : Bool) (n : Nat) (hn : n < 8) :
    let p := written m sp take f n
    written m sp take f (n + 1) = p.write64 (dest sp (index f n)) (word p sp take (index f n)) := by
  dsimp only
  rw [written, fresh m sp take f take n n hn (Nat.le_refl _)]

private theorem same_word (m : Memory) (a v : Addr) : (m.write64 a v).read64 a = v := by
  simpa [writeWords] using writeWords_word m a (fun _ => v) 1 0 (by decide) (by decide)

private theorem stored (m : Memory) (sp : Addr) (take f : Bool) (n i : Nat)
    (hn : n ≤ 8) (hi : i < n) :
    (written m sp take f n).read64 (dest sp (index f i)) = word m sp take (index f i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [written]
    by_cases last : i = n
    · subst i; exact same_word _ _ _
    refine Eq.trans ?_ (ih (by omega) (by omega))
    apply read64_eq_of_cells
    intro k
    apply write64_cells_outside
    have neq : index f i ≠ index f n := by unfold index; split <;> omega
    exact distinct sp _ _ (index_bound f (by omega)) (index_bound f (by omega)) neq false k

theorem complete (m : Memory) (sp : Addr) (take f : Bool) (i : Nat) (hi : i < 8) :
    (written m sp take f 8).read64 (dest sp i) =
      selectWord take (m.read64 (dest sp i)) (m.read64 (source sp i)) := by
  have a := stored m sp take f 8 (index f i) (by decide) (index_bound f hi)
  have eq : index f (index f i) = i := by cases f <;> simp [index] <;> omega
  rw [eq] at a
  rw [a,selectWord_eq]
  cases take <;> rfl

theorem outside (m : Memory) (sp : Addr) (take f : Bool) (n : Nat) (hn : n ≤ 8)
    (p : Addr) (far : 64 ≤ (p - (sp + 128#64)).toNat) :
    (written m sp take f n).cells p = m.cells p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [written]
    refine (write64_cells_outside _ _ _ _ ?_).trans (ih (by omega))
    have bound := index_bound f (show n < 8 by omega)
    rw [dest,offset,← BitVec.sub_sub, BitVec.toNat_sub, BitVec.toNat_ofNat]
    have cap := (p - (sp + 128#64)).isLt
    omega

theorem readable (m : Memory) (sp : Addr) (take f : Bool) (n : Nat) (p : Addr)
    (read : m.canRead p 8 = true) : (written m sp take f n).canRead p 8 = true := by
  induction n with
  | zero => exact read
  | succ n ih => exact canRead_write64 _ _ _ _ _ ih

theorem writable (m : Memory) (sp : Addr) (take f : Bool) (n : Nat) (p : Addr) :
    (written m sp take f n).canWrite p 8 = m.canWrite p 8 := by
  induction n <;> simp_all [written]

def iterate {State : Type} (step : State → State) (s : State) : Nat → State
  | 0 => s
  | n+1 => step (iterate step s n)

def trace {State Event : Type} (step : State → State) (events : State → List Event) (s : State) :
    Nat → List Event
  | 0 => []
  | n+1 => trace step events s n ++ events (iterate step s n)

theorem trace_eq {State Event : Type} (step : State → State) (events : State → List Event)
    (s t : State) (paired : ∀ i < 8, events (iterate step s i) = events (iterate step t i)) :
    trace step events s 8 = trace step events t 8 := by
  suffices ∀ n ≤ 8, trace step events s n = trace step events t n from this _ (by decide)
  intro n
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro hn
    rw [trace,trace,ih (by omega),paired _ (by omega)]

end Crypto.Secp256k1.Sign.Copy
