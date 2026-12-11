import Proofs.X25519MulStandard.ARM64Columns

namespace Crypto.X25519.Mul.Standard.ARM64


open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.X25519.Add (B Word)

theorem nextColumn_lt (x : Accumulator) : (nextColumn x).value < B ^ 2 := by
  have mid := x.middle.isLt
  have hi := x.high.isLt
  simp only [Accumulator.value, nextColumn, B, Nat.reducePow,
    show (0 : Word).toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero] at *
  omega

theorem columnValue_le (s : Arm64.State) (pairs : List (Arm64.Reg × Arm64.Reg)) :
    columnValue s pairs ≤ pairs.length * B ^ 2 := by
  induction pairs with
  | nil => simp [columnValue]
  | cons pair tail h =>
    obtain ⟨a,b⟩ := pair
    have prod : (s.readReg64 a).toNat * (s.readReg64 b).toNat < B * B :=
      Nat.mul_lt_mul_of_lt_of_lt (s.readReg64 a).isLt (s.readReg64 b).isLt
    simp only [columnValue, List.foldr_cons, List.length_cons, B, Nat.reducePow] at h ⊢
    simp only [B, Nat.reducePow] at prod
    omega

theorem column_step (s : Arm64.State) (off : Word) (pairs : List (Arm64.Reg × Arm64.Reg))
    (regular : ∀ p ∈ pairs, p.1 ∈ leftRegisters ∧ p.2 ∈ rightRegisters)
    (count : pairs.length ≤ 4)
    (carry : (readAccumulator s).value < B ^ 2)
    (align : s.spAligned = true) (writable : s.mem.canWrite (s.sp + off) 8 = true) :
    let total := (readAccumulator s).value + columnValue s pairs
    let t := runDecoded (column off pairs) s
    (readAccumulator t).value = total / B ∧ (readAccumulator t).value < B ^ 2 ∧
      ColumnsFrame s t ∧ t.mem = s.mem.write64 (s.sp + off) (BitVec.ofNat 64 total) := by
  have bound := columnValue_le s pairs
  have fit : (readAccumulator s).value + columnValue s pairs < B ^ 3 := by
    simp only [B, Nat.reducePow] at bound carry ⊢
    omega
  let mid := runDecoded (pairs.flatMap (fun (a,b) => multiplyAccumulate a b)) s
  obtain ⟨value, frame, mem⟩ := accumulate_column s pairs regular fit
  have midAlign : mid.spAligned = true := by
    unfold Arm64.State.spAligned at *
    rw [frame.stack]
    exact align
  have midWrite : mid.mem.canWrite (mid.sp + off) 8 = true := by
    rw [mem, frame.stack]
    exact writable
  obtain ⟨outValue, outMemory, _, _⟩ := emit_column_effect mid off midAlign midWrite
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
  rw [column, run_append]
  refine ⟨?_, ?_, frame.trans (emit_column_frame mid off midAlign midWrite), ?_⟩
  · rw [outValue, hi]
  · rw [outValue]
    exact nextColumn_lt _
  · rw [outMemory, mem, frame.stack, lo]

end Crypto.X25519.Mul.Standard.ARM64
