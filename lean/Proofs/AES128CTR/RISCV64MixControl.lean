import Proofs.AES128CTR.RISCV64MixRotate

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.Keccak256 (byteLength)

private def scalar (op : Crypto.RISCV64.Op) (width : Nat) : Op := .core (Crypto.Poly1305.RISCV64.scalar op width)

def mixColumnGate (skip : BitVec 64) : Op := scalar (.branch .eq 12 0 skip) 2

def mixRowStore (scratch : Bool) : List Op :=
  let addr : Reg := if scratch then 29#5 else 28#5
  [scalar (.add addr (if scratch then 2 else 10) 5) 4,
   scalar (.store .double (if scratch then 28 else 7) addr 0) 4]

def mixRowLatch : List Op :=
  [scalar (.addi 5 5 8) 2, scalar (.addi 28 0 64) 4, scalar (.branch .ltu 5 28 (-0x9c#64)) 4]

set_option maxRecDepth 8192 in
theorem mix_row_control_bound :
    (mixInstructions.drop 1)[106]?.bind decodeChunk = some (mixColumnGate 0x3a#64) ∧
    (((mixInstructions.drop 1).drop 119).take 2).mapM decodeChunk = some (mixRowStore true) ∧
    (((mixInstructions.drop 1).drop 121).take 2).mapM decodeChunk = some (mixRowStore false) ∧
    (((mixInstructions.drop 1).drop 123).take 3).mapM decodeChunk = some mixRowLatch ∧
    byteLength ((mixInstructions.drop 1).take 126) = 0x196 := by
  decide +kernel

theorem mix_column_gate_effect (s : CPU) (skip : BitVec 64) :
    (mixColumnGate skip).step s = {s with pc := s.pc + if s.reg 12#5 = 0#64 then skip else 2#64} := by
  by_cases zero : s.reg 12#5 = 0#64 <;>
    simp [mixColumnGate, scalar, Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      Crypto.RISCV64.Branch.taken, Crypto.RISCV64.CPU.advance, zero, show s.reg 0#5 = 0#64 from rfl]

def mixStoreAddress (s : CPU) (scratch : Bool) : BitVec 64 :=
  s.reg (if scratch then 2 else 10) + s.reg 5#5

def mixStoreValue (s : CPU) (scratch : Bool) : BitVec 64 := s.reg (if scratch then 28 else 7)

theorem mix_row_store_effect (s : CPU) (scratch : Bool) :
    let out := runDecoded (mixRowStore scratch) s
    out.mem = s.mem.write64 (mixStoreAddress s scratch) (mixStoreValue s scratch) ∧
    (∀ r : Reg, r ≠ (if scratch then 29#5 else 28#5) → out.reg r = s.reg r) ∧ out.pc = s.pc + 8#64 := by
  refine ⟨?_, ?_, ?_⟩
  · cases scratch <;>
      simp [mixRowStore, mixStoreAddress, mixStoreValue, runDecoded, scalar, Op.step, Crypto.Poly1305.RISCV64.scalar,
        Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
        Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.store]
  · intro r kept
    by_cases zero : r = 0#5
    · subst r
      cases scratch <;> rfl
    · cases scratch <;>
        simp_all [mixRowStore, runDecoded, scalar, Op.step, Crypto.Poly1305.RISCV64.scalar,
          Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
          Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put]
  · cases scratch <;>
      simp [mixRowStore, runDecoded, scalar, Op.step, Crypto.Poly1305.RISCV64.scalar,
        Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
        Crypto.RISCV64.Instruction.step, BitVec.add_assoc]

theorem mix_row_latch_effect (s : CPU) (i : Fin 8) (count : s.reg 5#5 = BitVec.ofNat 64 (8 * i.val)) :
    let out := runDecoded mixRowLatch s
    out.reg 5#5 = BitVec.ofNat 64 (8 * (i.val + 1)) ∧ out.mem = s.mem ∧
    (∀ r : Reg, r ≠ 5#5 → r ≠ 28#5 → out.reg r = s.reg r) ∧
    out.pc = s.pc + (if i.val + 1 < 8 then -0x96#64 else 10#64) := by
  let value := BitVec.ofNat 64 (8 * (i.val + 1))
  let update := (s.advance 2).put 5#5 value
  let prepared := (update.advance 4).put 28#5 64#64
  have arithmetic : value = s.reg 5#5 + 8#64 := by
    rw [count]
    simp only [value, Nat.mul_succ, BitVec.ofNat_add]
  have body : runDecoded mixRowLatch s = (scalar (.branch .ltu 5 28 (-0x9c#64)) 4).step prepared := by
    unfold mixRowLatch
    dsimp only [prepared, update]
    rw [arithmetic]
    rfl
  have first : prepared.reg 5#5 = value := by
    simp (config := {decide := true}) [prepared, update, Crypto.RISCV64.reg_put]
  have limit : prepared.reg 28#5 = 64#64 := by
    simp (config := {decide := true}) [prepared, Crypto.RISCV64.reg_put]
  have compare : BitVec.ult value 64#64 = decide (i.val + 1 < 8) := by
    fin_cases i <;> decide +kernel
  have finish : runDecoded mixRowLatch s = {prepared with
      pc := s.pc + (if i.val + 1 < 8 then -0x96#64 else 10#64)} := by
    rw [body]
    change (if BitVec.ult (prepared.reg 5#5) (prepared.reg 28#5) then
      {prepared with pc := prepared.pc + (-0x9c#64)} else prepared.advance 4) = _
    rw [first, limit, compare]
    have cursor : prepared.pc = s.pc + 6#64 := by
      change s.pc + 2#64 + 4#64 = _
      simp [BitVec.add_assoc]
    by_cases more : i.val + 1 < 8 <;>
      simp [more, cursor, Crypto.RISCV64.CPU.advance, BitVec.add_assoc]
  dsimp only
  rw [finish]
  refine ⟨first, rfl, ?_, rfl⟩
  intro r a b
  change prepared.reg r = _
  by_cases zero : r = 0#5
  · subst r
    rfl
  · simp [prepared, update, Crypto.RISCV64.reg_put, zero, a, b]

end Crypto.AES128CTR.RISCV64
