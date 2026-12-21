import Proofs.KzgVerifyBlobKzgProofBatch.CallerRestore
import Proofs.KzgVerifyBlobKzgProofBatch.CallerBorrow

set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.Examples
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.BlsMillerLoop (Stack)
open Crypto.Kzg.BatchResult (required)

/-- Disjoint buffers for every batch size in the typed vector suite.
    The payloads can carry any bytes, including malformed encodings. -/
def layout : Caller.Layout :=
  ⟨0x100000,⟨⟨0x300000,0x80000⟩,32⟩,⟨⟨0x400000,256⟩,40⟩,
    ⟨⟨0x410000,256⟩,48⟩,0x500000,0x800000⟩

def arm : Stack := ⟨0x900000,176,0,3856⟩
def x86 : Stack := ⟨0x900008,152,8,3688⟩
def riscv : Stack := ⟨0x900000,160,0,3904⟩

structure Size (v : Input) : Prop where
  blobs : v.blobs.size ≤ 3
  commitments : v.commitments.size ≤ 3
  proofs : v.proofs.size ≤ 3
  header : 8 ≤ v.capacity
  extent : v.capacity ≤ required 3

local instance (r : Region) : Decidable r.Valid := by unfold Region.Valid; infer_instance
local instance (k : Stack) : Decidable k.fits := by unfold Stack.fits; infer_instance

variable {v : Input}

private theorem before {l r : Region} (h : l.base.toNat + l.bytes ≤ r.base.toNat) :
    l.Disjoint r := by
  rintro q ⟨⟨_,hi⟩,lo,_⟩
  exact Nat.not_lt.mpr (h.trans lo) hi

private theorem after {l r : Region} (h : r.base.toNat + r.bytes ≤ l.base.toNat) :
    l.Disjoint r := fun q hit => before h q ⟨hit.2,hit.1⟩

theorem valid (h : Size v) : Caller.Valid layout v := by
  obtain ⟨b,c,p,lo,hi⟩ := h
  change v.capacity ≤ 2121728 at hi
  refine ⟨by decide, by decide,
    ⟨by decide,by decide,by decide,by decide,by decide,?_⟩,
    ⟨by decide,by decide,by decide,by decide,by decide,?_⟩,
    ⟨by decide,by decide,by decide,by decide,by decide,?_⟩,
    ?_,lo,by omega,by decide,by decide,by decide,?_,?_,?_⟩
  · change 32 + 131072 * v.blobs.size ≤ 524288
    omega
  · change 40 + 48 * v.commitments.size ≤ 256
    omega
  · change 48 + 48 * v.proofs.size ≤ 256
    omega
  · change 5242880 + v.capacity ≤ 2^64
    omega
  · apply before
    change 5242880 + v.capacity ≤ 8388608
    omega
  · intro j
    cases j <;> apply before <;> change _ ≤ 5242880 <;> decide
  · intro j
    cases j <;> apply before <;> decide

private theorem space (h : Size v) {k : Stack} (fit : k.fits)
    (sep : 8388616 ≤ k.full.base.toNat) : Caller.Space layout v k := by
  have hi : v.capacity ≤ 2121728 := h.extent
  refine ⟨valid h,fit,?_,?_,after sep⟩
  · intro j
    apply after
    apply Nat.le_trans _ sep
    cases j <;> decide
  · apply after
    apply Nat.le_trans _ sep
    change 5242880 + v.capacity ≤ 8388616
    omega

theorem frames (h : Size v) :
    Caller.Space layout v arm ∧ Caller.Space layout v x86 ∧
    Caller.Space layout v riscv ∧ Caller.ReturnSlot layout v x86 := by
  refine ⟨space h (by decide) (by decide),space h (by decide) (by decide),
    space h (by decide) (by decide),by decide,?_,before (by decide)⟩
  have hi : v.capacity ≤ 2121728 := h.extent
  apply before
  change 5242880 + v.capacity ≤ 9437192
  omega

theorem rowDomain (h : Size v) : (layout.buffers v).Valid v ↔
    required v.blobs.size ≤ v.capacity ∧ v.commitments.size = v.blobs.size ∧
    v.proofs.size = v.blobs.size :=
  ⟨fun g => ⟨g.ready.enough,g.commitments,g.proofs⟩,fun g => (valid h).buffers g.1 g.2.1 g.2.2⟩

def owned (k : Stack) (v : Input) (q : Address) : Prop :=
  (layout.scratch v).Contains q ∨ layout.out.Contains q ∨ k.full.Contains q

def scope (k : Stack) (v : Input) : BorrowScope :=
  ⟨fun q => ¬ owned k v q,owned k v⟩

theorem grants {k : Stack} (h : Caller.Space layout v k) :
    Caller.Borrow (scope k v) layout v k ∧
    (∀ j q, (layout.source j).Contains q → (scope k v).shared q) ∧
    (∀ q, (scope k v).shared q → ¬(scope k v).exclusive q) := by
  have allBytes : ∀ q, (scope k v).protected q :=
    fun q => (Classical.em (owned k v q)).symm
  refine ⟨⟨fun _ q _ => allBytes q,fun q _ => allBytes q,fun q _ => allBytes q,
    fun q _ => allBytes q,fun _ q _ => allBytes q⟩,?_,fun _ free => free⟩
  intro j q hit conflict
  rcases conflict with a | b | c
  · exact h.valid.stable j q ⟨hit,a⟩
  · exact h.valid.output j q ⟨hit,b⟩
  · exact h.inputs j q ⟨c,hit⟩

def possible (v : Input) : Prop :=
  Caller.Space layout v arm ∧ Caller.Space layout v x86 ∧ Caller.Space layout v riscv ∧
  Caller.ReturnSlot layout v x86

open EthLib.Cryptography.Kzg (TrustedSetup Blob Bytes48)

theorem witnesses (settings : TrustedSetup) (blob : Blob) (key proof : Bytes48) :
    (∃ v, possible v ∧ v.capacity = 8 ∧ reference v = (1,none)) ∧
    (∃ v, possible v ∧ v.capacity = required 1 ∧ reference v = (15,none)) ∧
    (∃ v, possible v ∧ v.blobs.size = 0 ∧ (layout.buffers v).Valid v) ∧
    (∃ v, possible v ∧ v.blobs.size = 1 ∧ (layout.buffers v).Valid v) := by
  let small : Input := ⟨settings,#[blob],#[],#[],8⟩
  let bad : Input := ⟨settings,#[blob],#[key],#[],required 1⟩
  let zero : Input := ⟨settings,#[],#[],#[],required 0⟩
  let one : Input := ⟨settings,#[blob],#[key],#[proof],required 1⟩
  have a : Size small := by constructor <;> simp [small,required]
  have b : Size bad := by constructor <;> simp [bad,required]
  have c : Size zero := by constructor <;> simp [zero,required]
  have d : Size one := by constructor <;> simp [one,required]
  exact ⟨⟨small,frames a,rfl,by rw [reference]; exact BatchResult.short _ (by simp [small,required])⟩,
    ⟨bad,frames b,rfl,mismatch bad (Nat.le_refl _) (.inr (by simp [bad]))⟩,
    ⟨zero,frames c,rfl,(rowDomain c).mpr ⟨Nat.le_refl _,rfl,rfl⟩⟩,
    ⟨one,frames d,rfl,(rowDomain d).mpr ⟨Nat.le_refl _,rfl,rfl⟩⟩⟩

#print axioms grants
#print axioms witnesses
#print axioms frames
#print axioms rowDomain
end Crypto.Kzg.VerifyBlobKzgProofBatch.Examples
