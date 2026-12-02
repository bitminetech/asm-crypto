import Proofs.AES128CTR.RISCV64Counter
import Proofs.AES128CTR.RISCV64Transpose
import Proofs.AES128CTR.CounterEncoding

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.Keccak256 (byteLength decodeSequence)

private def scalar (op : Crypto.RISCV64.Op) (width : Nat) : Op :=
  .core (Crypto.Poly1305.RISCV64.scalar op width)

private def loadByte (dst : Reg) (index : Nat) : Op :=
  scalar (.load .byte dst 11 (BitVec.ofNat 64 index)) 4

private def appendByteCode (dst : Reg) (index : Nat) : List Op :=
  [scalar (.slli dst dst 8) 2, loadByte 31 index, scalar (.or dst dst 31) 4]

private def byteIndices (base : Nat) : List Nat :=
  [base + 1, base + 2, base + 3, base + 4, base + 5, base + 6, base + 7]

private def loadWordCode (dst : Reg) (base : Nat) : List Op :=
  loadByte dst base :: (byteIndices base).flatMap (appendByteCode dst)

def loadCounterWordCode (low : Bool) : List Op :=
  if low then loadWordCode 23 8 else loadWordCode 22 0

private def decoded :=
  decodeSequence decodeChunk Op.width (byteLength ctrXorInstructions) 0 ctrXorInstructions

set_option maxRecDepth 8192 in
theorem load_counter_bound :
    (decoded.map fun entries => (entries.filter fun p => 0x26 ≤ p.1 && p.1 < 0xba).map Prod.snd) =
      some (loadCounterWordCode false ++ loadCounterWordCode true) := by
  decide +kernel

private theorem packed_be (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    (((((((b0.zeroExtend 64 <<< 8 ||| b1.zeroExtend 64) <<< 8 ||| b2.zeroExtend 64)
      <<< 8 ||| b3.zeroExtend 64) <<< 8 ||| b4.zeroExtend 64) <<< 8 ||| b5.zeroExtend 64)
      <<< 8 ||| b6.zeroExtend 64) <<< 8 ||| b7.zeroExtend 64) =
      Arm64.rev64 (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0) := by
  unfold Arm64.rev64
  simp (config := {decide := true}) only [BitVec.extractLsb'_append_eq_of_le, BitVec.extractLsb'_append_eq_right,
    Nat.reduceSub]
  simp only [BitVec.append_def]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;> simp (disch := decide) only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeftZeroExtend,
    BitVec.getLsbD_setWidth', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_of_ge,
    Nat.reduceLT, Nat.reduceSub, Nat.zero_add, decide_true, decide_false,
    Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and, Bool.or_false, Bool.false_or]

private def readByte (s : CPU) (index : Nat) : BitVec 64 :=
  (s.mem.read8 (s.reg 11#5 + BitVec.ofNat 64 index)).zeroExtend 64

private theorem append_byte_effect (s : CPU) (dst : Reg) (index : Nat)
    (general : dst ≠ 0#5) (input : dst ≠ 11#5) (temporary : dst ≠ 31#5) :
    let out := runDecoded (appendByteCode dst index) s
    out.reg dst = (s.reg dst <<< 8) ||| readByte s index ∧ out.mem = s.mem ∧
      (∀ r : Reg, r ≠ dst → r ≠ 31#5 → out.reg r = s.reg r) ∧ out.pc = s.pc + 10#64 := by
  constructor
  · simp (config := {decide := true}) [appendByteCode, loadByte, readByte, runDecoded,
      scalar, Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      Crypto.RISCV64.Width.load, general, input.symm, temporary]
  · refine ⟨?_, ?_, ?_⟩
    · rfl
    · intro r other scratch
      by_cases zero : r = 0#5
      · subst r
        rfl
      · simp (config := {decide := true}) [appendByteCode, loadByte, runDecoded,
          scalar, Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
          Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
          zero, other, scratch]
    · simp [appendByteCode, loadByte, runDecoded, scalar, Op.step, Crypto.Poly1305.RISCV64.scalar,
        Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
        Crypto.RISCV64.Instruction.step, BitVec.add_assoc]

private theorem append_bytes_effect (s : CPU) (dst : Reg) (indices : List Nat)
    (general : dst ≠ 0#5) (input : dst ≠ 11#5) (temporary : dst ≠ 31#5) :
    let out := runDecoded (indices.flatMap (appendByteCode dst)) s
    out.reg dst = indices.foldl (fun (acc : BitVec 64) i => (acc <<< 8) ||| readByte s i) (s.reg dst) ∧ out.mem = s.mem ∧
      (∀ r : Reg, r ≠ dst → r ≠ 31#5 → out.reg r = s.reg r) ∧
      out.pc = s.pc + BitVec.ofNat 64 (10 * indices.length) := by
  induction indices generalizing s with
  | nil => exact ⟨rfl, rfl, fun _ _ _ => rfl, (BitVec.add_zero _).symm⟩
  | cons index rest ih =>
    let next := runDecoded (appendByteCode dst index) s
    obtain ⟨value, mem, regs, pc⟩ := append_byte_effect s dst index general input temporary
    obtain ⟨result, finalMem, finalRegs, finalPC⟩ := ih next
    have base : next.reg 11#5 = s.reg 11#5 := regs 11#5 input.symm (by decide)
    have same (i : Nat) : readByte next i = readByte s i := by
      change next.mem = s.mem at mem
      rw [readByte, readByte, mem, base]
    simp only [List.flatMap_cons, run_append, List.foldl_cons, List.length_cons]
    refine ⟨?_, finalMem.trans mem, fun r rd rt => (finalRegs r rd rt).trans (regs r rd rt), ?_⟩
    · rw [result, value]
      simp only [same]
    · rw [finalPC, pc, Nat.mul_succ, BitVec.ofNat_add]
      exact (BitVec.add_assoc _ _ _).trans (congrArg (s.pc + ·) (BitVec.add_comm _ _))

private theorem read_packed_word (s : CPU) (base : Nat) :
    (byteIndices base).foldl (fun (acc : BitVec 64) i => (acc <<< 8) ||| readByte s i) (readByte s base) =
      Arm64.rev64 (s.mem.read64 (s.reg 11#5 + BitVec.ofNat 64 base)) := by
  simp only [byteIndices, List.foldl_cons, List.foldl_nil, readByte, Arm64.Memory.read64, BitVec.ofNat_add,
    ← BitVec.add_assoc, BitVec.add_zero]
  exact packed_be _ _ _ _ _ _ _ _

set_option maxRecDepth 4096 in
set_option maxHeartbeats 550000 in
private theorem load_word_effect (s : CPU) (dst : Reg) (base : Nat)
    (general : dst ≠ 0#5) (source : dst ≠ 11#5) (temporary : dst ≠ 31#5) :
    let out := runDecoded (loadWordCode dst base) s
    out.reg dst = Arm64.rev64 (s.mem.read64 (s.reg 11#5 + BitVec.ofNat 64 base)) ∧ out.mem = s.mem ∧
      (∀ r : Reg, r ≠ dst → r ≠ 31#5 → out.reg r = s.reg r) ∧ out.pc = s.pc + 74#64 := by
  let initial := (s.advance 4).put dst (readByte s base)
  let indices := byteIndices base
  have first : (loadByte dst base).step s = initial := by
    simp [loadByte, readByte, scalar, Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      Crypto.RISCV64.Width.load, initial]
  have shape : runDecoded (loadWordCode dst base) s = runDecoded (indices.flatMap (appendByteCode dst)) initial := by
    simp only [loadWordCode, runDecoded, List.foldl_cons, first, indices]
  have keep (r : Reg) (other : r ≠ dst) : initial.reg r = s.reg r := by
    change ((s.advance 4).put dst (readByte s base)).reg r = s.reg r
    by_cases zero : r = 0#5
    · subst r; rfl
    · simp [zero, other]
  have keptBytes (i : Nat) : readByte initial i = readByte s i := by
    have mem : initial.mem = s.mem := rfl
    rw [readByte, readByte, mem, keep 11#5 source.symm]
  have initValue : initial.reg dst = readByte s base := by
    change ((s.advance 4).put dst (readByte s base)).reg dst = _
    rw [Crypto.RISCV64.reg_put, if_neg (show dst ≠ (0 : Reg) from general), if_pos rfl]
  obtain ⟨value, mem, regs, pc⟩ := append_bytes_effect initial dst indices general source temporary
  dsimp only
  rw [shape]
  refine ⟨?_, mem, fun r rd rt => (regs r rd rt).trans (keep r rd), ?_⟩
  · rw [value, initValue, show indices = byteIndices base from rfl]
    simpa only [keptBytes] using read_packed_word s base
  · rw [pc]
    change s.pc + 4#64 + BitVec.ofNat 64 (10 * indices.length) = _
    change s.pc + 4#64 + 70#64 = _
    simp [BitVec.add_assoc]

theorem load_counter_word_effect (s : CPU) (low : Bool) :
    let out := runDecoded (loadCounterWordCode low) s
    let dst : Reg := if low then 23 else 22
    let disp : BitVec 64 := if low then 8 else 0
    out.reg dst = Arm64.rev64 (s.mem.read64 (s.reg 11#5 + disp)) ∧ out.mem = s.mem ∧
      (∀ r : Reg, r ≠ dst → r ≠ 31#5 → out.reg r = s.reg r) ∧ out.pc = s.pc + 74#64 := by
  cases low
  · exact load_word_effect s 22 0 (by decide) (by decide) (by decide)
  · exact load_word_effect s 23 8 (by decide) (by decide) (by decide)

def runLoadCounter (s : CPU) := runDecoded (loadCounterWordCode false ++ loadCounterWordCode true) s

theorem load_counter_effect (s : CPU) :
    let out := runLoadCounter s
    counterRegisters out = readCounter s.mem (s.reg 11#5) ∧ out.mem = s.mem ∧ out.pc = s.pc + 148#64 := by
  let high := runDecoded (loadCounterWordCode false) s
  obtain ⟨first, firstMem, firstRegs, firstPC⟩ := load_counter_word_effect s false
  obtain ⟨second, secondMem, secondRegs, secondPC⟩ := load_counter_word_effect high true
  have arg : high.reg 11#5 = s.reg 11#5 := firstRegs 11 (by decide) (by decide)
  unfold runLoadCounter
  rw [run_append]
  refine ⟨?_, secondMem.trans firstMem, ?_⟩
  · change counterRegisters (runDecoded (loadCounterWordCode true) high) = _
    simp only [counterRegisters, readCounter]
    have keepHigh : (runDecoded (loadCounterWordCode true) high).reg 22#5 = high.reg 22#5 :=
      secondRegs 22#5 (by decide) (by decide)
    rw [keepHigh]
    change high.reg 22#5 = _ at first
    change (runDecoded (loadCounterWordCode true) high).reg 23#5 =
      Arm64.rev64 (high.mem.read64 (high.reg 11#5 + 8#64)) at second
    change high.mem = s.mem at firstMem
    change high.reg 22#5 = Arm64.rev64 (s.mem.read64 (s.reg 11#5 + 0#64)) at first
    rw [first, second, firstMem, arg, BitVec.add_zero]
  · change (runDecoded (loadCounterWordCode true) high).pc = _
    rw [secondPC]
    change high.pc = _ at firstPC
    rw [firstPC]
    simp [BitVec.add_assoc]

end Crypto.AES128CTR.RISCV64
