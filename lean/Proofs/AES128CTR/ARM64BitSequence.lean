import Proofs.AES128CTR.ARM64ByteTranspose

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (runDecoded)

structure TransposeMasks (s : Arm64.State) : Prop where
  distance7 : s.readReg64 .x11 = 0x00AA00AA00AA00AA#64
  distance14 : s.readReg64 .x12 = 0x0000CCCC0000CCCC#64
  distance28 : s.readReg64 .x13 = 0x00000000F0F0F0F0#64

private theorem outsideWord_ne (i : Fin 8) (r : BitVec 5) (external : outsideWords r) :
    r ≠ wordRegister i := by
  intro same
  have value := congrArg BitVec.toNat same
  have inside := i.isLt
  unfold wordRegister at value
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 + i.val < 2 ^ 5)] at value
  rcases external with low | high <;> omega

private theorem wordRegister_injective {i j : Fin 8} (same : wordRegister i = wordRegister j) : i = j := by
  apply Fin.ext
  have values := congrArg BitVec.toNat same
  unfold wordRegister at values
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; omega : 2 + i.val < 2 ^ 5),
    Nat.mod_eq_of_lt (by have := j.isLt; omega : 2 + j.val < 2 ^ 5)] at values
  omega

private theorem wordScratch_ne (i : Fin 8) : wordRegister i ≠ 10#5 := by
  intro same
  have values := congrArg BitVec.toNat same
  have inside := i.isLt
  unfold wordRegister at values
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 + i.val < 2 ^ 5)] at values
  change 2 + i.val = 10 at values
  omega

private theorem run_append (a b : List Arm64.Instr) (s : Arm64.State) :
    runDecoded (a ++ b) s = runDecoded b (runDecoded a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons op rest ih => exact ih (Arm64.execInstWithSvc Arm64.noSyscalls op s)

private theorem transposeBitParts (indices : List (Fin 8)) (s : Arm64.State)
    (distinct : indices.Nodup) (masks : TransposeMasks s) :
    let out := runDecoded (indices.flatMap transposeWordCode) s
    (∀ i, wordState out i = if i ∈ indices then transposeBits (wordState s i) else wordState s i) ∧
      (∀ r, outsideWords r → out.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
      out.mem = s.mem ∧ out.status = s.status ∧ out.sp = s.sp ∧
      out.pc = s.pc + BitVec.ofNat 64 (48 * indices.length) := by
  induction indices generalizing s with
  | nil => simp [runDecoded]
  | cons first rest ih =>
    have members := List.nodup_cons.mp distinct
    let next := runDecoded (transposeWordCode first) s
    obtain ⟨word, regs, mem, live, sp, pc⟩ :=
      transpose_word_effect s first masks.distance7 masks.distance14 masks.distance28
    have outside (r : BitVec 5) (external : outsideWords r) : next.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
      have scratch : r ≠ 10#5 := by
        intro eq
        subst r
        exact (by unfold outsideWords; decide : ¬outsideWords 10#5) external
      exact regs r scratch (outsideWord_ne first r external)
    have newMasks : TransposeMasks next :=
      ⟨(outside 11 (by unfold outsideWords; decide)).trans masks.distance7,
        (outside 12 (by unfold outsideWords; decide)).trans masks.distance14,
        (outside 13 (by unfold outsideWords; decide)).trans masks.distance28⟩
    obtain ⟨words', regs', mem', live', sp', pc'⟩ := ih next members.2 newMasks
    simp only [List.flatMap_cons, run_append, List.length_cons]
    refine ⟨?_, fun r ext => (regs' r ext).trans (outside r ext), mem'.trans mem, live'.trans live,
      sp'.trans sp, ?_⟩
    · intro i
      rw [words' i]
      by_cases same : i = first
      · subst i
        simp only [members.1, if_false, List.mem_cons_self, if_true]
        exact word
      · have others : wordState next i = wordState s i :=
          regs (wordRegister i) (wordScratch_ne i) (fun eq => same (wordRegister_injective eq))
        rw [others]
        simp only [List.mem_cons, same, false_or]
    · rw [pc', pc, BitVec.add_assoc, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_comm (48#64)]

def bitTransposeCode : List Arm64.Instr := (List.finRange 8).flatMap transposeWordCode

theorem bit_transpose_effect (s : Arm64.State) (masks : TransposeMasks s) :
    let out := runDecoded bitTransposeCode s
    wordState out = (fun i => transposeBits (wordState s i)) ∧
      (∀ r, outsideWords r → out.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
      out.mem = s.mem ∧ out.status = s.status ∧ out.sp = s.sp ∧ out.pc = s.pc + 384#64 := by
  have distinct : (List.finRange 8).Nodup := by decide +kernel
  obtain ⟨words, regs, mem, live, sp, pc⟩ := transposeBitParts (List.finRange 8) s distinct masks
  refine ⟨?_, regs, mem, live, sp, pc⟩
  funext i
  have member : i ∈ List.finRange 8 := by fin_cases i <;> decide
  simpa only [bitTransposeCode, if_pos member] using words i

end Crypto.AES128CTR.ARM64
