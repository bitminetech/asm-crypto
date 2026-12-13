import Proofs.Poly1305.RISCV64Init
import Proofs.Poly1305.Emit

namespace Crypto.Poly1305.RISCV64

open Crypto.RISCV64 (Addr CPU)

def emitBody : List Op :=
  [scalar (.load .double 12#5 10#5 0#64) 2,
   scalar (.load .double 13#5 10#5 8#64) 2,
   scalar (.load .double 14#5 10#5 16#64) 2,
   scalar (.addi 15#5 12#5 5#64) 4,
   .sltu 5#5 15#5 12#5,
   scalar (.add 16#5 13#5 5#5) 4,
   .sltu 5#5 16#5 5#5,
   scalar (.add 17#5 14#5 5#5) 4,
   scalar (.srli 17#5 17#5 2#6) 4,
   .sltu 17#5 0#5 17#5,
   .core (.core (.sub 17#5 0#5 17#5)),
   scalar (.xor 5#5 12#5 15#5) 4,
   scalar (.and 5#5 5#5 17#5) 4,
   scalar (.xor 12#5 12#5 5#5) 4,
   scalar (.xor 5#5 13#5 16#5) 4,
   scalar (.and 5#5 5#5 17#5) 4,
   scalar (.xor 13#5 13#5 5#5) 4,
   scalar (.load .double 6#5 10#5 48#64) 4,
   scalar (.load .double 7#5 10#5 56#64) 4,
   scalar (.add 12#5 12#5 6#5) 2,
   .sltu 5#5 12#5 6#5,
   scalar (.add 13#5 13#5 7#5) 2,
   scalar (.add 13#5 13#5 5#5) 2,
   scalar (.store .double 12#5 11#5 0#64) 2,
   scalar (.store .double 13#5 11#5 8#64) 2]

def emitSuffix : List Op := [scalar (.addi 10#5 0#5 0#64) 2, scalar .ret 2]

def emitProgram : List Op := emitBody ++ emitSuffix

theorem emit_program_decoded : emitInstructions.mapM decodeChunk = some emitProgram := by
  decide +kernel

theorem carry_bit (a b : Word) :
    (if (a + b).toNat < a.toNat then (1#64 : Word) else 0#64) =
      BitVec.ofNat 64 (addWord a b false).2.toNat := by
  rw [addWord_carry]
  by_cases carry : (a + b).toNat < a.toNat
  · simp only [carry, if_pos, decide_true, Bool.toNat_true]
  · simp only [carry, if_neg, decide_false, Bool.toNat_false]
    rfl

theorem carry_bit_right (a b : Word) :
    (if (a + b).toNat < b.toNat then (1#64 : Word) else 0#64) =
      BitVec.ofNat 64 (addWord a b false).2.toNat := by
  have same : addWord a b false = addWord b a false := by simp [addWord, Nat.add_comm]
  rw [same]
  simpa [BitVec.add_comm] using carry_bit b a

private theorem mask_select (x y : Word) (c : Bool) :
    x ^^^ ((x ^^^ y) &&& (0#64 - BitVec.ofNat 64 c.toNat)) = if c then y else x := by
  cases c <;> simp <;> bv_kernel

private theorem flag_top (w : Word) :
    (if 0 < (w >>> (2 : Nat)).toNat then (1#64 : Word) else 0#64) = BitVec.ofNat 64 (decide (4 ≤ w.toNat)).toNat := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  by_cases high : 4 ≤ w.toNat <;> simp [high]

theorem add_flag (w : Word) (c : Bool) :
    addWord w (BitVec.ofNat 64 c.toNat) false = addWord w 0#64 c := by
  cases c <;> simp [addWord, radix]

theorem emit_alu (h0 h1 h2 s0 s1 : Word) :
    let g0 := h0 + 5#64
    let loCarry := if g0.toNat < h0.toNat then 1#64 else 0#64
    let g1 := h1 + loCarry
    let hiCarry := if g1.toNat < loCarry.toNat then 1#64 else 0#64
    let g2 := h2 + hiCarry
    let mask := 0#64 - (if 0 < (g2 >>> (2 : Nat)).toNat then 1#64 else 0#64)
    let a := h0 ^^^ ((h0 ^^^ g0) &&& mask)
    let b := h1 ^^^ ((h1 ^^^ g1) &&& mask)
    let tag0 := a + s0
    let tag1 := b + s1 + (if tag0.toNat < s0.toNat then 1#64 else 0#64)
    (tag0, tag1) = emitLimbs h0 h1 h2 s0 s1 := by
  simp only [carry_bit, carry_bit_right, add_flag, flag_top, mask_select, decide_eq_true_eq]
  unfold emitLimbs addPair
  simp only [addWord_add, addWord_result, Bool.toNat_false, BitVec.add_zero]
  split <;> simp_all [BitVec.add_assoc]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 9700000 in
theorem emit_serial (s : CPU) :
    let p := s.reg 10#5
    let tag := s.reg 11#5
    let result := emitLimbs (s.mem.read64 p) (s.mem.read64 (p + 8#64)) (s.mem.read64 (p + 16#64))
      (s.mem.read64 (p + 48#64)) (s.mem.read64 (p + 56#64))
    let out := execute emitProgram s
    out.mem = (s.mem.write64 tag result.1).write64 (tag + 8#64) result.2 ∧
      out.pc = s.reg 1#5 &&& ~~~(1#64) := by
  have alu := emit_alu (s.mem.read64 (s.reg 10#5)) (s.mem.read64 (s.reg 10#5 + 8#64))
    (s.mem.read64 (s.reg 10#5 + 16#64)) (s.mem.read64 (s.reg 10#5 + 48#64)) (s.mem.read64 (s.reg 10#5 + 56#64))
  have low := congrArg Prod.fst alu
  have high := congrArg Prod.snd alu
  simp at low high
  simp (config := {decide := true}) [emitProgram, emitBody, emitSuffix, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load,
    Crypto.RISCV64.Width.store]
  rw [high, low]

theorem emit_status (s : CPU) : (execute emitProgram s).reg 10#5 = 0#64 := by
  rw [emitProgram, execute_append]
  let before := execute emitBody s
  change (execute emitSuffix before).reg 10#5 = 0#64
  simp [emitSuffix, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put]

end Crypto.Poly1305.RISCV64
