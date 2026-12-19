import Proofs.BlsMillerLoop.RISCVPointTable

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFp12Square.RISCV64 (localPool)
open Crypto.BlsFpPow.RISCV64.Standard (Window)

variable {b : Buffers} {k : Stack} {s t : Crypto.RISCV64.CPU} {m n : Arm64.Memory} {p : Word}

structure SquareTable (b : Buffers) (k : Stack) (s : Crypto.RISCV64.CPU) (m : Arm64.Memory) : Prop where
  code : ∀ j : BlsFp12Square.RISCV64.Image, Protected b k (j.region s)
  pools : ∀ op, Protected b k (BlsFp12Square.RISCV64.arithmeticPool s op)
  values : ∀ op, readWords m (BlsFp12Square.RISCV64.arithmeticPool s op).base = modulusWords
  inverse : m.read64 ((BlsFp12Square.RISCV64.arithmeticPool s .multiply).base + 48#64) =
    BitVec.ofNat 64 BlsFpMul.negInverse
  window : ∀ op, Window (BlsFp12Square.RISCV64.arithmeticPool s op)
  auxiliary : ∀ op, Protected b k (localPool s op)
  localValue : ∀ op, readWords m (localPool s op).base = modulusWords
  localWindow : ∀ op, Window (localPool s op)

theorem SquareTable.move (h : SquareTable b k s m) (pc : t.pc = s.pc) :
    SquareTable b k t m := by
  cases s
  cases t
  simp only at pc
  subst_vars
  exact ⟨h.code,h.pools,h.values,h.inverse,h.window,h.auxiliary,h.localValue,h.localWindow⟩

theorem SquareTable.noWrite (h : SquareTable b k s m) (w : written b k.full p) :
    ¬BlsFp12Square.RISCV64.constants s p := by
  rintro (⟨op,hit⟩|⟨op,hit⟩)
  · exact (h.pools op).outside p w hit
  · exact (h.auxiliary op).outside p w hit

theorem SquareTable.current (h : SquareTable b k s m) (same : Preserves b k m n) :
    SquareTable b k s n := by
  have width : (BlsFp12Square.RISCV64.arithmeticPool s .multiply).bytes = 56 := by
    rfl
  refine ⟨h.code,h.pools,?_,((h.pools .multiply).inv (by rw [width]) same).trans h.inverse,
    h.window,h.auxiliary,?_,h.localWindow⟩
  · intro op
    apply Eq.trans _ (h.values op)
    apply (h.pools op).field _ same
    cases op with
    | add | subtract => exact Nat.le_refl 48
    | multiply => rw [width]; decide
  · intro op
    apply Eq.trans _ (h.localValue op)
    apply (h.auxiliary op).field _ same
    cases op with
    | rotate hi => cases hi <;> exact Nat.le_refl 48
    | _ => exact Nat.le_refl 48

structure LineTable (b : Buffers) (k : Stack) (s : Crypto.RISCV64.CPU) (m : Arm64.Memory) : Prop where
  code : ∀ j : BlsFp12MulLineStandard.RISCV64.Image, Protected b k (j.region s)
  pools : ∀ op, Protected b k (BlsFp12MulLineStandard.RISCV64.arithmeticPool s op)
  values : ∀ op, readWords m (BlsFp12MulLineStandard.RISCV64.arithmeticPool s op).base = modulusWords
  inverse : m.read64 ((BlsFp12MulLineStandard.RISCV64.arithmeticPool s .multiply).base + 48#64) =
    BitVec.ofNat 64 BlsFpMul.negInverse
  window : ∀ op, Window (BlsFp12MulLineStandard.RISCV64.arithmeticPool s op)

theorem LineTable.move (h : LineTable b k s m) (pc : t.pc = s.pc) :
    LineTable b k t m := by
  cases s
  cases t
  simp only at pc
  subst_vars
  exact ⟨h.code,h.pools,h.values,h.inverse,h.window⟩

theorem LineTable.noWrite (h : LineTable b k s m) (w : written b k.full p) :
    ¬BlsFp12MulLineStandard.RISCV64.constants s p := by
  rintro ⟨op,hit⟩
  exact (h.pools op).outside p w hit

theorem LineTable.current (h : LineTable b k s m) (same : Preserves b k m n) :
    LineTable b k s n := by
  have width : (BlsFp12MulLineStandard.RISCV64.arithmeticPool s .multiply).bytes = 56 := by
    rfl
  refine ⟨h.code,h.pools,?_,((h.pools .multiply).inv (by rw [width]) same).trans h.inverse,
    h.window⟩
  · intro op
    apply Eq.trans _ (h.values op)
    apply (h.pools op).field _ same
    cases op with
    | add | subtract => exact Nat.le_refl 48
    | multiply => rw [width]; decide

#print axioms SquareTable.move
#print axioms SquareTable.noWrite
#print axioms SquareTable.current
#print axioms LineTable.move
#print axioms LineTable.noWrite
#print axioms LineTable.current

end Crypto.BlsMillerLoop.RISCV64
