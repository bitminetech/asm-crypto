import Proofs.KzgVerifyCellKzgProofBatch.Examples
import Proofs.KzgRecoverCellsAndKzgProofs.Data

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace Crypto.Kzg
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.BlsMillerLoop (Stack)
open EthLib.Cryptography.Kzg (TrustedSetup)
open BatchResult (required)

namespace RecoverCellsAndKzgProofs.Examples

def arm : Stack := ⟨0x900000,96,0,2464⟩
def x86 : Stack := ⟨0x900008,88,8,2352⟩
def riscv : Stack := ⟨0x900000,128,0,2592⟩

private theorem after {l r : Region} (h : r.base.toNat + r.bytes ≤ l.base.toNat) :
    l.Disjoint r := by
  rintro q ⟨⟨lo,_⟩,_,hi⟩
  exact Nat.not_lt.mpr (h.trans lo) hi

variable {v : Input}

private theorem space (h : layout.Valid v) {k : Stack} (fit : k.fits)
    (sep : 8388608 ≤ k.full.base.toNat) : layout.Space v k := by
  refine ⟨h,fit,?_,?_,after (Nat.le_trans (by decide) sep),after (Nat.le_trans (by decide) sep)⟩
  · intro j
    apply after
    apply Nat.le_trans _ sep
    cases j <;> decide
  · apply after
    apply Nat.le_trans _ sep
    by_contra overflow
    have hit : (layout.scratch v).Contains layout.result := ⟨by change 4194304 ≤ 7340032; decide,
      Nat.lt_of_le_of_lt (by decide) (Nat.lt_of_not_ge overflow)⟩
    exact h.workResult layout.result ⟨hit,by decide,by decide⟩

local instance (k : Stack) : Decidable k.fits := by unfold Stack.fits; infer_instance

theorem frames (h : layout.Valid v) :
    layout.Space v arm ∧ layout.Space v x86 ∧ layout.Space v riscv :=
  ⟨space h (by decide) (by decide),space h (by decide) (by decide),space h (by decide) (by decide)⟩

def owned (k : Stack) (v : Input) (q : Address) : Prop :=
  (layout.scratch v).Contains q ∨ layout.output.Contains q ∨ layout.out.Contains q ∨ k.full.Contains q

def scope (k : Stack) (v : Input) : BorrowScope := ⟨fun q => ¬owned k v q,owned k v⟩

theorem grants {k : Stack} (h : layout.Space v k) :
    (∀ j q, (layout.source j).Contains q → (scope k v).shared q) ∧
    (∀ q, (scope k v).exclusive q ↔ owned k v q) ∧
    (∀ q, (scope k v).shared q → ¬(scope k v).exclusive q) := by
  refine ⟨?_,fun _ => Iff.rfl,fun _ free => free⟩
  intro j q hit conflict
  rcases conflict with a | b | c | d
  · exact (h.valid.fixed j).1 q ⟨hit,a⟩
  · exact (h.valid.fixed j).2.1 q ⟨hit,b⟩
  · exact (h.valid.fixed j).2.2 q ⟨hit,c⟩
  · exact h.inputs j q ⟨d,hit⟩

def possible (v : Input) : Prop :=
  layout.Space v arm ∧ layout.Space v x86 ∧ layout.Space v riscv

theorem witnesses (setup : TrustedSetup) :
    (∃ v, possible v ∧ v.capacity = 8 ∧ reference v = (1,none)) ∧
    (∃ v, possible v ∧ v.capacity = required 0 ∧ reference v = (15,none)) ∧
    (∃ v, possible v ∧ ∃ result, reference v = (0,some result)) := by
  let small : Input := ⟨setup,[],#[],8⟩
  let bad : Input := ⟨setup,[],#[zeroCell],required 0⟩
  have a : layout.Valid small := by apply valid <;> simp [small,required]
  have b : layout.Valid bad := by apply valid <;> simp [bad,required]
  obtain ⟨v,_,_,ok,_,_,_,ref⟩ := success setup 64 (by decide) (by decide)
  exact ⟨⟨small,frames a,rfl,by rw [reference]; exact BatchResult.short _ (by simp [small,required])⟩,
    ⟨bad,frames b,rfl,mismatch bad (Nat.le_refl _) (by simp [bad])⟩,
    ⟨v,frames ok,_,ref⟩⟩

end RecoverCellsAndKzgProofs.Examples

namespace VerifyCellKzgProofBatch.Examples
variable {v : Input}

def owned (k : Stack) (v : Input) (q : Address) : Prop :=
  (layout.scratch v).Contains q ∨ layout.out.Contains q ∨ k.full.Contains q

def scope (k : Stack) (v : Input) : BorrowScope := ⟨fun q => ¬owned k v q,owned k v⟩

theorem grants {k : Stack} (h : layout.Space v k) :
    (∀ j q, (layout.source j).Contains q → (scope k v).shared q) ∧
    (∀ q, (scope k v).exclusive q ↔ owned k v q) ∧
    (∀ q, (scope k v).shared q → ¬(scope k v).exclusive q) := by
  refine ⟨?_,fun _ => Iff.rfl,fun _ free => free⟩
  intro j q hit conflict
  rcases conflict with a | b | d
  · exact (h.valid.stable j).1 q ⟨hit,a⟩
  · exact (h.valid.stable j).2 q ⟨hit,b⟩
  · exact h.inputs j q ⟨d,hit⟩

def possible (v : Input) : Prop :=
  layout.Space v arm ∧ layout.Space v x86 ∧ layout.Space v riscv

theorem witnesses (setup : TrustedSetup) :
    (∃ v, possible v ∧ v.capacity = 8 ∧ reference v = (1,none)) ∧
    (∃ v, possible v ∧ v.capacity = required 0 ∧ reference v = (15,none)) ∧
    (∃ v, possible v ∧ ∃ result, reference v = (0,some result)) := by
  let small : Input := ⟨setup,#[],[],#[],#[],8⟩
  let bad : Input := ⟨setup,#[],[],#[RecoverCellsAndKzgProofs.Examples.zeroCell],#[],required 0⟩
  have a : Size small := by constructor <;> simp [small,required]
  have b : Size bad := by constructor <;> simp [bad,required]
  obtain ⟨x,y,z,_,ref⟩ := success setup 1 (by decide)
  exact ⟨⟨small,frames a,rfl,by rw [reference]; exact BatchResult.short _ (by simp [small,required])⟩,
    ⟨bad,frames b,rfl,mismatch bad (Nat.le_refl _) (.inl (by simp [bad]))⟩,
    ⟨repeated setup 1,⟨x,y,z⟩,_,ref⟩⟩

end VerifyCellKzgProofBatch.Examples

end Crypto.Kzg
