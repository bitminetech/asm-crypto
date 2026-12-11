import Proofs.X25519MulStandard.RISCV64Columns
import Proofs.X25519MulStandard.ARM64ColumnStep
import Proofs.X25519Add.RISCV64Frames

namespace Crypto.X25519.Mul.Standard.RISCV64


open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.X25519.Add (Word B)
open Crypto.X25519.Add.RISCV64 (scalar execute_append)

def accumClobbers : List Reg := [5, 6, 7, 29, 30, 31]

def Kept (s t : CPU) : Prop := ∀ r : Reg, r ∉ accumClobbers → t.reg r = s.reg r

theorem Kept.trans {s t u : CPU} (st : Kept s t) (tu : Kept t u) : Kept s u :=
  fun r hr => (tu r hr).trans (st r hr)

set_option maxHeartbeats 2000000 in
theorem accumulate_frame (s : CPU) (a b : Reg) :
    let t := execute (multiplyAccumulate a b) s
    Kept s t ∧ t.mem = s.mem := by
  refine ⟨?_, ?_⟩
  · intro r outside
    simp only [accumClobbers, List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
    obtain ⟨r5, r6, r7, r29, r30, r31⟩ := outside
    change r ≠ 5#5 at r5
    change r ≠ 6#5 at r6
    change r ≠ 7#5 at r7
    change r ≠ 29#5 at r29
    change r ≠ 30#5 at r30
    change r ≠ 31#5 at r31
    by_cases zr : r = 0#5
    · subst r
      exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · simp (config := {decide := true}) [multiplyAccumulate, add, scalar, execute, List.foldl_cons, List.foldl_nil,
        Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
        Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_put,
        zr, r5, r6, r7, r29, r30, r31, if_false]
  · simp only [multiplyAccumulate, add, scalar, execute, List.foldl_cons, List.foldl_nil,
      Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.memory_advance, Crypto.RISCV64.memory_put]

abbrev Products := List (Reg × Reg)

def columnValue (s : CPU) (pairs : Products) : Nat :=
  pairs.foldr (fun (a,b) n => (s.reg a).toNat * (s.reg b).toNat + n) 0

def Regular (pairs : Products) : Prop :=
  ∀ p ∈ pairs, p.1 ∈ leftOperands ∧ p.2 ∈ rightOperands

theorem values_preserved {s t : CPU} (kept : Kept s t) {ps : Products} (regular : Regular ps) :
    columnValue t ps = columnValue s ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨ha,hb⟩ := regular p List.mem_cons_self
    have av : p.1 ∉ accumClobbers := by
      have disjoint : ∀ r : Reg, r ∈ leftOperands → r ∉ accumClobbers := by decide +kernel
      exact disjoint _ ha
    have bv : p.2 ∉ accumClobbers := by
      have disjoint : ∀ r : Reg, r ∈ rightOperands → r ∉ accumClobbers := by decide +kernel
      exact disjoint _ hb
    have tail := ih (fun q hit => regular q (List.mem_cons_of_mem _ hit))
    unfold columnValue at tail
    simp only [columnValue, List.foldr_cons, kept _ av, kept _ bv, tail]

theorem accumulate_column (s : CPU) (pairs : Products) (regular : Regular pairs)
    (fit : (readAccumulator s).value + columnValue s pairs < B ^ 3) :
    let t := execute (pairs.flatMap (fun (a,b) => multiplyAccumulate a b)) s
    (readAccumulator t).value = (readAccumulator s).value + columnValue s pairs ∧
      Kept s t ∧ t.mem = s.mem := by
  induction pairs generalizing s with
  | nil => exact ⟨by simp [columnValue, execute], fun _ _ => rfl, rfl⟩
  | cons p tail ih =>
    obtain ⟨a,b⟩ := p
    obtain ⟨aOK, bOK⟩ := regular (a,b) List.mem_cons_self
    let m := execute (multiplyAccumulate a b) s
    have result : (readAccumulator m).value = (readAccumulator s).value + (s.reg a).toNat * (s.reg b).toNat := by
      have native := multiply_accumulate_effect s a b aOK bOK
      change readAccumulator m = _ at native
      rw [native]
      apply accumulate_no_wrap
      simp only [columnValue, List.foldr_cons] at fit
      omega
    obtain ⟨held, mem⟩ := accumulate_frame s a b
    have remains : Regular tail := fun q hit => regular q (List.mem_cons_of_mem _ hit)
    have values := values_preserved held remains
    have nextFit : (readAccumulator m).value + columnValue m tail < B ^ 3 := by
      rw [result, values]
      simpa [columnValue, Nat.add_assoc] using fit
    obtain ⟨next, frame, mMem⟩ := ih m remains nextFit
    rw [List.flatMap_cons, execute_append]
    refine ⟨?_, held.trans frame, mMem.trans mem⟩
    rw [next, result, values]
    simp [columnValue, Nat.add_assoc]

private theorem column_bound (s : CPU) (pairs : Products) : columnValue s pairs ≤ pairs.length * B ^ 2 := by
  induction pairs with
  | nil => simp [columnValue]
  | cons p tail h =>
    have prod : (s.reg p.1).toNat * (s.reg p.2).toNat < B * B :=
      Nat.mul_lt_mul_of_lt_of_lt (s.reg p.1).isLt (s.reg p.2).isLt
    cases p
    simp only [columnValue, List.foldr_cons, List.length_cons, B, Nat.reducePow] at h ⊢
    simp only [B, Nat.reducePow] at prod
    omega

theorem emit_effect (s : CPU) (off : Word) :
    let t := execute (emitColumn off) s
    readAccumulator t = nextColumn (readAccumulator s) ∧ Kept s t ∧
      t.mem = s.mem.write64 (s.reg 2 + off) (readAccumulator s).low := by
  refine ⟨?_, ?_, rfl⟩
  · simp (config := {decide := true}) [readAccumulator, nextColumn, emitColumn, execute,
      saveStack, move, clear, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step]
    exact Crypto.RISCV64.reg_zero s
  · intro r outside
    simp only [accumClobbers, List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
    obtain ⟨_, _, _, r29, r30, r31⟩ := outside
    change r ≠ 29#5 at r29
    change r ≠ 30#5 at r30
    change r ≠ 31#5 at r31
    by_cases zr : r = 0#5
    · subst r
      exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · simp [emitColumn, execute, saveStack, move, clear, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
        Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, zr, r29, r30, r31]

theorem column_effect (s : CPU) (off : Word) (pairs : Products) (regular : Regular pairs)
    (count : pairs.length ≤ 4) (carry : (readAccumulator s).value < B ^ 2) :
    let total := (readAccumulator s).value + columnValue s pairs
    let t := execute (column off pairs) s
    (readAccumulator t).value = total / B ∧ (readAccumulator t).value < B ^ 2 ∧
      Kept s t ∧ t.mem = s.mem.write64 (s.reg 2 + off) (BitVec.ofNat 64 total) := by
  have bound := column_bound s pairs
  have fit : (readAccumulator s).value + columnValue s pairs < B ^ 3 := by
    simp only [B, Nat.reducePow] at bound carry ⊢
    omega
  let mid := execute (pairs.flatMap (fun (a,b) => multiplyAccumulate a b)) s
  obtain ⟨value, frame, mem⟩ := accumulate_column s pairs regular fit
  obtain ⟨outAcc, outFrame, outMem⟩ := emit_effect mid off
  have split := split_column (readAccumulator mid)
  have word := (readAccumulator mid).low.isLt
  let total := (readAccumulator s).value + columnValue s pairs
  have lo : (readAccumulator mid).low = BitVec.ofNat 64 total := by
    apply BitVec.eq_of_toNat_eq
    change (readAccumulator mid).low.toNat = total % B
    rw [show total = (readAccumulator mid).value from value.symm, split]
    simp only [B, Nat.reducePow] at word ⊢
    omega
  have hi : (nextColumn (readAccumulator mid)).value = total / B := by
    rw [show total = (readAccumulator mid).value from value.symm, split]
    simp only [B, Nat.reducePow] at word ⊢
    omega
  rw [column, execute_append]
  refine ⟨?_, ?_, frame.trans outFrame, ?_⟩
  · rw [outAcc, hi]
  · rw [outAcc]
    exact ARM64.nextColumn_lt _
  · rw [outMem, mem, frame 2 (by decide), lo]

end Crypto.X25519.Mul.Standard.RISCV64
