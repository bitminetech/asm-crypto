import Proofs.AES128CTR.RISCV64MixLeaf
import Proofs.AES128CTR.RISCV64SboxLeaf

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.Keccak256 (byteLength)

private def scalar (op : Crypto.RISCV64.Op) (width : Nat) : Op :=
  .core (Crypto.Poly1305.RISCV64.scalar op width)

def encryptPC (base : BitVec 64) (offset : Nat) : BitVec 64 :=
  base + BitVec.ofNat 64 (encrypt4Offset + offset)

def aesCall (displacement : BitVec 64) : Op := .core (.core (.core (.jal 1#5 displacement)))

private def move (dst src : Reg) : Op := scalar (.add dst 0 src) 2
private def immediate (dst : Reg) (value : BitVec 64) : Op := scalar (.addi dst 0 value) 2

def bitsliceDirectionAddress (base : BitVec 64) (inverse : Bool) : BitVec 64 :=
  base + BitVec.ofNat 64 (literalsOffset + (if inverse then 22 else 14))

def bitsliceDirectionArgument (disp : BitVec 64) : List Op :=
  [scalar (.auipc 11 0x1000) 4, scalar (.addi 11 11 disp) 4]

def encryptForwardArguments : List Op := [move 9 10, move 18 11, move 10 18] ++ bitsliceDirectionArgument (-0xaa#64)
def encryptForwardCall : Op := aesCall 0x86#64
def encryptRoundStart : Op := immediate 19 1#64
def encryptSboxArguments : List Op := [move 10 18]
def encryptSboxCall : Op := aesCall 0x4da#64
def encryptMixScalarArguments : List Op :=
  [move 10 18, scalar (.slli 11 19 6) 4, scalar (.add 11 11 9) 2,
    scalar (.addi 12 19 (-10#64)) 4, .core (.sltu 12 0 12)]
def encryptMixSelectorArgument : List Op :=
  [scalar (.slli 12 12 3) 2, scalar (.auipc 5 0x1000) 4,
    scalar (.addi 5 5 (-0xf4#64)) 4, scalar (.add 12 12 5) 2]
def encryptMixArguments : List Op := encryptMixScalarArguments ++ encryptMixSelectorArgument
def encryptMixCall : Op := aesCall 0x9da#64
def encryptRoundLatch : List Op :=
  [scalar (.addi 19 19 1) 2, immediate 5 10, scalar (.branch .geu 5 19 (-42#64)) 4]
def encryptInverseArguments : List Op := [move 10 18] ++ bitsliceDirectionArgument (-0x104#64)
def encryptInverseCall : Op := aesCall 0x24#64

set_option maxRecDepth 8192 in
theorem encrypt_control_bound :
    byteLength (encrypt4Instructions.take 14) = 0x1c ∧
    ((encrypt4Instructions.drop 14).take 6).mapM decodeChunk = some (encryptForwardArguments ++ [encryptForwardCall]) ∧
    encrypt4Instructions[30]?.bind decodeChunk = some encryptRoundStart ∧
    ((encrypt4Instructions.drop 31).take 2).mapM decodeChunk = some (encryptSboxArguments ++ [encryptSboxCall]) ∧
    ((encrypt4Instructions.drop 33).take 10).mapM decodeChunk = some (encryptMixArguments ++ [encryptMixCall]) ∧
    ((encrypt4Instructions.drop 43).take 3).mapM decodeChunk = some encryptRoundLatch ∧
    ((encrypt4Instructions.drop 46).take 4).mapM decodeChunk = some (encryptInverseArguments ++ [encryptInverseCall]) := by
  decide +kernel

theorem encrypt_call_targets :
    BitVec.ofNat 64 encrypt4Offset + (0x2a#64 + 0x86#64) = BitVec.ofNat 64 bitsliceOffset ∧
    BitVec.ofNat 64 encrypt4Offset + (0x56#64 + 0x4da#64) = BitVec.ofNat 64 sboxOffset ∧
    BitVec.ofNat 64 encrypt4Offset + (0x76#64 + 0x9da#64) = BitVec.ofNat 64 mixOffset ∧
    BitVec.ofNat 64 encrypt4Offset + (0x8c#64 + 0x24#64) = BitVec.ofNat 64 bitsliceOffset := by
  decide +kernel

theorem aes_call_effect (s : CPU) (displacement : BitVec 64) :
    (aesCall displacement).step s = {s.put 1#5 (s.pc + 4#64) with pc := s.pc + displacement} := rfl

def encryptRoundKey (s : CPU) (round : Fin 10) : BitVec 64 :=
  s.reg 9#5 + BitVec.ofNat 64 (64 * (round.val + 1))

def encryptColumnMode (round : Fin 10) : BitVec 64 := if round.val = 9 then 0#64 else 1#64

private theorem zero_register (s : CPU) : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s

private theorem advance_put (s : CPU) (r : Reg) (val : BitVec 64) (n : Nat) :
    (s.put r val).advance n = (s.advance n).put r val := rfl

private theorem advance_sum (s : CPU) (m n : Nat) : (s.advance m).advance n = s.advance (m + n) := by
  simp [Crypto.RISCV64.CPU.advance, BitVec.ofNat_add, BitVec.add_assoc]

private theorem put_last (s : CPU) (r : Reg) (first last : BitVec 64) :
    (s.put r first).put r last = s.put r last := by simp [Crypto.RISCV64.CPU.put, Vector.set_set]

theorem encrypt_forward_arguments_effect (s : CPU) :
    runDecoded encryptForwardArguments s =
      ((((s.advance 14).put 9#5 (s.reg 10#5)).put 18#5 (s.reg 11#5)).put 10#5 (s.reg 11#5)).put 11#5 (s.pc + 6#64 + 0x1000#64 + (-0xaa#64)) := by
  simp (config := {decide := true}) [encryptForwardArguments, runDecoded, move, bitsliceDirectionArgument, scalar, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, advance_put, advance_sum,
    Crypto.RISCV64.reg_put, zero_register, BitVec.add_assoc]
  simp [Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.put, BitVec.add_assoc,
    show s.reg 0#5 = 0#64 from rfl]

theorem encrypt_inverse_arguments_effect (s : CPU) :
    runDecoded encryptInverseArguments s = ((s.advance 10).put 10#5 (s.reg 18#5)).put 11#5 (s.pc + 2#64 + 0x1000#64 + (-0x104#64)) := by
  simp (config := {decide := true}) [encryptInverseArguments, runDecoded, move, bitsliceDirectionArgument, scalar, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, advance_put, advance_sum,
    Crypto.RISCV64.reg_put, zero_register, BitVec.add_assoc]
  simp [Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.put, BitVec.add_assoc,
    show s.reg 0#5 = 0#64 from rfl]

theorem encrypt_round_start_effect (s : CPU) :
    encryptRoundStart.step s = (s.advance 2).put 19#5 1#64 := by
  simp [encryptRoundStart, immediate, scalar, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, zero_register]

theorem encrypt_sbox_arguments_effect (s : CPU) :
    runDecoded encryptSboxArguments s = (s.advance 2).put 10#5 (s.reg 18#5) := by
  simp [encryptSboxArguments, runDecoded, move, scalar, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, zero_register]

private theorem round_shift (n : Fin 10) :
    BitVec.ofNat 64 (n.val + 1) <<< 6 = BitVec.ofNat 64 (64 * (n.val + 1)) := by
  fin_cases n <;> decide +kernel

private theorem round_mode (n : Fin 10) :
    (if (0#64).toNat < (BitVec.ofNat 64 (n.val + 1) + (-10#64)).toNat then 1#64 else 0#64) = encryptColumnMode n := by
  fin_cases n <;> decide +kernel

private theorem mix_key_arguments (s : CPU) (n : Fin 10) (index : s.reg 19#5 = BitVec.ofNat 64 (n.val + 1)) :
    runDecoded (encryptMixScalarArguments.take 3) s =
      ((s.advance 8).put 10#5 (s.reg 18#5)).put 11#5 (encryptRoundKey s n) := by
  have key : (BitVec.ofNat 64 (n.val + 1) <<< 6) + s.reg 9#5 = encryptRoundKey s n := by
    rw [round_shift, encryptRoundKey, BitVec.add_comm]
  simp (config := {decide := true}) [encryptMixScalarArguments, runDecoded, move, scalar, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, advance_put, advance_sum,
    Crypto.RISCV64.reg_put, zero_register, index, key, put_last]

private theorem mix_column_decode (s : CPU) :
    runDecoded (encryptMixScalarArguments.drop 3) s =
      (.core (.sltu 12 0 12) : Op).step ((s.advance 4).put 12#5 (s.reg 19#5 + (-10#64))) := rfl

private theorem mix_column_argument (s : CPU) (n : Fin 10) (index : s.reg 19#5 = BitVec.ofNat 64 (n.val + 1)) :
    runDecoded (encryptMixScalarArguments.drop 3) s = (s.advance 8).put 12#5 (encryptColumnMode n) := by
  let prepared := (s.advance 4).put 12#5 (s.reg 19#5 + (-10#64))
  let value := if (prepared.reg 0#5).toNat < (prepared.reg 12#5).toNat then 1#64 else 0#64
  have sltu : (.core (.sltu 12 0 12) : Op).step prepared = (prepared.advance 4).put 12#5 value := rfl
  have computed : prepared.reg 12#5 = s.reg 19#5 + (-10#64) := by
    dsimp only [prepared]
    simp (config := {decide := true}) only [Crypto.RISCV64.reg_put, if_true, if_false]
  have flag : value = encryptColumnMode n := by
    dsimp only [value]
    rw [zero_register, computed, index]
    exact round_mode n
  rw [mix_column_decode, show _ = _ from sltu, flag]
  change (((s.advance 4).put 12#5 (s.reg 19#5 + (-10#64))).advance 4).put 12#5 (encryptColumnMode n) = _
  rw [advance_put, advance_sum, put_last]

theorem encrypt_mix_scalar_arguments_effect (s : CPU) (n : Fin 10)
    (index : s.reg 19#5 = BitVec.ofNat 64 (n.val + 1)) :
    runDecoded encryptMixScalarArguments s =
      (((s.advance 16).put 10#5 (s.reg 18#5)).put 11#5 (encryptRoundKey s n)).put 12#5 (encryptColumnMode n) := by
  let prefixState := runDecoded (encryptMixScalarArguments.take 3) s
  have shape : runDecoded encryptMixScalarArguments s = runDecoded (encryptMixScalarArguments.drop 3) prefixState := by
    unfold prefixState
    rw [← run_append, List.take_append_drop]
  have args := mix_key_arguments s n index
  have still : prefixState.reg 19#5 = BitVec.ofNat 64 (n.val + 1) := by
    rw [show prefixState = _ from args]
    simp (config := {decide := true}) [Crypto.RISCV64.reg_put, index]
  rw [shape, mix_column_argument prefixState n still, show prefixState = _ from args]
  simp only [advance_put, advance_sum]

theorem encrypt_mix_arguments_effect (s : CPU) (n : Fin 10)
    (index : s.reg 19#5 = BitVec.ofNat 64 (n.val + 1)) :
    runDecoded encryptMixArguments s =
      ((((s.advance 28).put 10#5 (s.reg 18#5)).put 11#5 (encryptRoundKey s n)).put
        5#5 (s.pc + 18#64 + 0x1000#64 + (-0xf4#64))).put
        12#5 ((encryptColumnMode n <<< 3) + (s.pc + 18#64 + 0x1000#64 + (-0xf4#64))) := by
  rw [encryptMixArguments, run_append, encrypt_mix_scalar_arguments_effect s n index]
  simp (config := {decide := true}) [encryptMixSelectorArgument, runDecoded, scalar, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, advance_put, advance_sum,
    Crypto.RISCV64.reg_put, zero_register, BitVec.add_assoc, put_last]
  simp [Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.put, BitVec.add_assoc, Vector.set_set, Vector.set_comm]

private theorem round_control_arithmetic (n : Fin 10) :
    BitVec.ofNat 64 (n.val + 1) + 1#64 = BitVec.ofNat 64 (n.val + 2) ∧
    BitVec.ult 10#64 (BitVec.ofNat 64 (n.val + 2)) = decide (¬ n.val + 1 < 10) := by
  fin_cases n <;> decide +kernel

theorem encrypt_round_latch_effect (s : CPU) (n : Fin 10) (index : s.reg 19#5 = BitVec.ofNat 64 (n.val + 1)) :
    runDecoded encryptRoundLatch s =
      { (s.put 19#5 (BitVec.ofNat 64 (n.val + 2))).put 5#5 10#64 with
        pc := s.pc + if n.val + 1 < 10 then -38#64 else 8#64 } := by
  let ready := ((s.advance 4).put 19#5 (BitVec.ofNat 64 (n.val + 2))).put 5#5 10#64
  have args : runDecoded (encryptRoundLatch.take 2) s = ready := by
    unfold encryptRoundLatch
    simp (config := {decide := true}) [runDecoded, scalar, immediate, Op.step, Crypto.Poly1305.RISCV64.scalar,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.put,
      BitVec.add_assoc, index, (round_control_arithmetic n).1, ready, zero_register]
  have shape : runDecoded encryptRoundLatch s =
      (scalar (.branch .geu 5 19 (-42#64)) 4).step (runDecoded (encryptRoundLatch.take 2) s) := rfl
  rw [shape, args]
  have count : ready.reg 19#5 = BitVec.ofNat 64 (n.val + 2) := by
    simp (config := {decide := true}) [ready, Crypto.RISCV64.reg_put]
  have limit : ready.reg 5#5 = 10#64 := by simp (config := {decide := true}) [ready, Crypto.RISCV64.reg_put]
  change (if !BitVec.ult (ready.reg 5#5) (ready.reg 19#5) then {ready with pc := ready.pc + (-42#64)}
      else ready.advance 4) = _
  rw [count, limit, (round_control_arithmetic n).2]
  by_cases more : n.val + 1 < 10 <;>
    simp [more, ready, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.put, BitVec.add_assoc]

end Crypto.AES128CTR.RISCV64
