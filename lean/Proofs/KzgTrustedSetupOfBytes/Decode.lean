import Reference.KzgTrustedSetupOfBytes
import Reference.BlsG1Uncompress
import Reference.BlsG2Uncompress
import Proofs.KzgBitReversal.EthLib

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.TrustedSetupOfBytes

open EthLib.Cryptography.Kzg (KzgError TrustedSetup)
open EthLib.Cryptography.Bls (G1 G2 Fp)

theorem block_get {width n : Nat} (b : ByteArray) (size : b.size = n * width)
    (i : Fin n) (j : Fin width) :
    (block width b i.val)[j.val] = b[i.val * width + j.val]'(by
      have h := Nat.mul_le_mul_right width i.isLt
      rw [Nat.succ_mul] at h
      omega) := by
  have h := Nat.mul_le_mul_right width i.isLt
  rw [Nat.succ_mul] at h
  have bound : i.val * width + j.val < b.data.size := by rw [ByteArray.size_data]; omega
  simp only [block,Vector.getElem_ofFn,getElem?_pos b.data (i.val * width + j.val) bound,Option.getD_some]
  rfl

theorem decode_g1 (w : Vector UInt8 48) :
    TrustedSetup.decodeG1 ⟨w.toArray⟩ = (G1.uncompress w).mapError (fun _ => .invalidTrustedSetup) := by
  simp [TrustedSetup.decodeG1,EthLib.Base.exactBytes?,EthLib.Base.exactArray?]

theorem decode_g2 (w : Vector UInt8 96) :
    TrustedSetup.decodeG2 ⟨w.toArray⟩ = (G2.uncompress w).mapError (fun _ => .invalidTrustedSetup) := by
  simp [TrustedSetup.decodeG2,EthLib.Base.exactBytes?,EthLib.Base.exactArray?]

private theorem list_success {α β ε : Type} (f : α → Except ε β) (xs : List α) (ys : List β)
    (ok : xs.mapM f = .ok ys) :
    ys.length = xs.length ∧ ∀ (i : Nat) (hx : i < xs.length) (hy : i < ys.length),
      f xs[i] = .ok ys[i] := by
  induction xs generalizing ys with
  | nil =>
    change Except.ok [] = Except.ok ys at ok
    cases ok
    simp
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    cases ex : f x <;> rw [ex] at ok
    · cases ok
    cases et : xs.mapM f <;> rw [et] at ok
    · cases ok
    cases ok
    obtain ⟨len,atIndex⟩ := ih _ et
    refine ⟨congrArg Nat.succ len, ?_⟩
    intro i hx hy
    cases i with
    | zero => exact ex
    | succ i => exact atIndex i (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy)

theorem array_success {α β ε : Type} (f : α → Except ε β) (xs : Array α) (ys : Array β)
    (ok : xs.mapM f = .ok ys) :
    ys.size = xs.size ∧ ∀ (i : Nat) (hx : i < xs.size) (hy : i < ys.size),
      f xs[i] = .ok ys[i] := by
  rw [Array.mapM_eq_mapM_toList] at ok
  cases e : xs.toList.mapM f <;> rw [e] at ok
  · cases ok
  cases ok
  simpa using list_success f xs.toList _ e

private theorem list_complete {α β ε : Type} (f : α → Except ε β) (xs : List α)
    (valid : ∀ x ∈ xs, ∃ y, f x = .ok y) : ∃ ys, xs.mapM f = .ok ys := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨y,head⟩ := valid x (by simp)
    obtain ⟨ys,tail⟩ := ih fun z h => valid z (List.mem_cons_of_mem _ h)
    rw [List.mapM_cons,head,tail]
    exact ⟨y::ys,rfl⟩


theorem mapped {α β ε : Type} {n : Nat} (f : α → Except ε β) (x : Fin n → α) (y : Fin n → β)
    (good : ∀ i, f (x i) = .ok (y i)) :
    (Array.ofFn x).mapM f = .ok (Array.ofFn y) := by
  have allGood : ∀ a ∈ (Array.ofFn x).toList, ∃ b, f a = .ok b := by
    intro a mem
    obtain ⟨i,eq⟩ := Array.mem_ofFn.mp (show a ∈ Array.ofFn x from by simpa using mem)
    exact ⟨y i,by rw [← eq]; exact good i⟩
  obtain ⟨out,h⟩ := list_complete _ _ allGood
  have pass : (Array.ofFn x).mapM f = .ok out.toArray := by
    rw [Array.mapM_eq_mapM_toList,h]
    rfl
  obtain ⟨size,atIndex⟩ := array_success _ _ _ pass
  rw [pass]
  apply congrArg Except.ok
  apply Array.ext
  · rw [size,Array.size_ofFn,Array.size_ofFn]
  · intro i hi hj
    have atI := atIndex i (by rw [← size]; exact hi) hi
    rw [Array.getElem_ofFn,good] at atI
    rw [Array.getElem_ofFn]
    exact (Except.ok.inj atI).symm

theorem rejected {α β ε : Type} {n : Nat} (f : α → Except ε β) (x : Fin n → α)
    (i : Fin n) (bad : ∀ b, f (x i) ≠ .ok b) :
    ∃ e, (Array.ofFn x).mapM f = .error e := by
  cases h : (Array.ofFn x).mapM f with
  | error e => exact ⟨e,rfl⟩
  | ok ys =>
    obtain ⟨size,atIndex⟩ := array_success _ _ _ h
    have bound : i.val < (Array.ofFn x).size := by simp
    have atI := atIndex i.val bound (by rw [size];exact bound)
    rw [Array.getElem_ofFn] at atI
    exact (bad _ atI).elim

#print axioms block_get
#print axioms decode_g1
#print axioms decode_g2
#print axioms array_success
#print axioms mapped
#print axioms rejected

end Crypto.Kzg.TrustedSetupOfBytes
