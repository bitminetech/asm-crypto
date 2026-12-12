import Proofs.Ed25519PointDecode.RISCV64WritePoint

namespace Crypto.Ed25519.PointDecode.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Instruction Branch)
open Crypto.Baseline
open Crypto.Poly1305.RISCV64 (execute Op scalar caller_enter_execution)
open Crypto.Ed25519.FePow.RISCV64 (fieldAt)
open EthLib.Base.ByteOrder (ofLE)
open Crypto.X25519.Add (ofLE_words Words B)
open PointEncode (Encoding)

theorem rangeKeepsRegisters (s : CPU) (r : Reg) (nonzero : r ≠ 0#5)
    (not5 : r ≠ 5#5) (not6 : r ≠ 6#5) : (runRange s).reg r = s.reg r := by
  have k5 : 5 ≠ r.toNat := fun h => not5 (BitVec.eq_of_toNat_eq h.symm)
  have k6 : 6 ≠ r.toNat := fun h => not6 (BitVec.eq_of_toNat_eq h.symm)
  have words (u : CPU) : (execute rangeWords u).reg r = u.reg r := by
    simp (config := { decide := true }) [rangeWords, execute, scalar, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
      Branch.taken, CPU.advance, CPU.put, CPU.reg, nonzero, not5, not6, Ne.symm not5, Ne.symm not6]
    split <;> simp_all [k5, k6, Ne.symm k5, Ne.symm k6]
  have top (u : CPU) : (execute rangeTop u).reg r = u.reg r := by
    simp (config := { decide := true }) [rangeTop, execute, scalar, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
      Branch.taken, CPU.advance, CPU.put, CPU.reg, nonzero, not6, Ne.symm not6]
    split <;> simp_all [k5, k6, Ne.symm k5, Ne.symm k6]
  have low (u : CPU) : (execute rangeLow u).reg r = u.reg r := by
    simp (config := { decide := true }) [rangeLow, execute, scalar, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
      Branch.taken, CPU.advance, CPU.put, CPU.reg, nonzero, not6, Ne.symm not6]
    split <;> simp_all [k5, k6, Ne.symm k5, Ne.symm k6]
  unfold runRange
  dsimp only
  split
  · split
    · exact (low _).trans ((top _).trans (words _))
    · exact (top _).trans (words _)
  · exact words _

attribute [local irreducible] runRange initConstants in
theorem initializedEntryABI {s : CPU} (frame : (frameArea s).Valid)
    (input : (inputArea s).Valid) (separate : (frameArea s).Disjoint (inputArea s)) :
    (initializedEntry s).reg 8#5 = s.reg 11#5 ∧
    ((initializedEntry s).reg 9#5).toNat = canonicalInteger s / 2^255 := by
  let entry := savedFrame s
  let prepared := preparedInput entry
  let checked := runRange prepared
  let init := initializedEntry s
  have savedOutput : entry.reg 11#5 = s.reg 11#5 := by
    simp (config := { decide := true }) [entry, savedFrame, CPU.reg, (caller_enter_execution s 352).1, CPU.put]
  have initialOut : prepared.reg 8#5 = s.reg 11#5 := by
    have move := (readInput_effect entry).2.2.2.1
    exact (show prepared.reg 8#5 = (execute readInput entry).reg 8#5 by
      simp only [prepared, preparedInput, CPU.reg, (writeOrdinate_effect (execute readInput entry)).2.1]).trans
      (move.trans savedOutput)
  have sign : (prepared.reg 9#5).toNat = canonicalInteger s / 2^255 :=
    (rangeFromEntry_effect s frame input separate).1
  have outputStable : checked.reg 8#5 = prepared.reg 8#5 := rangeKeepsRegisters _ _ (by decide) (by decide) (by decide)
  have signStable : checked.reg 9#5 = prepared.reg 9#5 := rangeKeepsRegisters _ _ (by decide) (by decide) (by decide)
  have h : init.reg 8#5 = checked.reg 8#5 ∧ init.reg 9#5 = checked.reg 9#5 := by
    exact ⟨(initConstants_effect checked).2.2.1, (initConstants_effect checked).2.2.2.1⟩
  exact ⟨h.1.trans (outputStable.trans initialOut), (congrArg BitVec.toNat (h.2.trans signStable)).trans sign⟩

theorem referenceEncoding (s : CPU) :
    ofLE (fieldAt s (s.reg 10#5)) = canonicalInteger s := by
  unfold fieldAt
  rw [ofLE_words]
  simp only [Crypto.X25519.Add.RISCV64.memoryWords, Words.value, B, canonicalInteger, assemble]
  rfl

end Crypto.Ed25519.PointDecode.RISCV64
