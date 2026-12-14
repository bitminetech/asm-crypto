import Proofs.Secp256k1ModPow.RISCVDecode
import Proofs.X25519Invert.RISCV64SailRetire

namespace Crypto.Secp256k1.ModPow.RISCV64

open Crypto.RISCV64 (Addr CPU Reg)
open Crypto.X25519.Invert.RISCV64 (Op scalar valid)

def run (code : List Op) (s : CPU) : CPU := code.foldl (fun state op => op.step state) s

theorem code_admitted : code.all valid = true := by decide +kernel

def exponentAddress (s : CPU) (bit : Fin 256) : Addr := s.reg 18 + BitVec.ofNat 64 (8 * (bit.val / 64))

theorem exponent_offset (bit : Fin 256) :
    ((BitVec.ofNat 64 bit.val >>> 6) <<< 3) = BitVec.ofNat 64 (8 * (bit.val / 64)) := by
  have all : ∀ i : Fin 256, ((BitVec.ofNat 64 i.val >>> 6) <<< 3) = BitVec.ofNat 64 (8 * (i.val / 64)) := by decide +kernel
  exact all bit

private theorem shift_count (bit : Fin 256) : ((BitVec.ofNat 64 bit.val).setWidth 6).toNat = bit.val % 64 := by
  have all : ∀ i : Fin 256, ((BitVec.ofNat 64 i.val).setWidth 6).toNat = i.val % 64 := by decide +kernel
  exact all bit

structure Examined (s t : CPU) (bit : Fin 256) : Prop where
  word : t.reg 5 = (BitVec.ofBool ((s.mem.read64 (exponentAddress s bit)).getLsbD (bit.val % 64))).zeroExtend 64
  pc : t.pc = s.pc + 20#64
  memory : t.mem = s.mem
  kept : ∀ r, r ≠ 5 → t.reg r = s.reg r

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 8192 in
theorem examine_effect (s : CPU) (bit : Fin 256) (counter : s.reg 20 = BitVec.ofNat 64 bit.val) :
    Examined s (run examineBit s) bit := by
  constructor
  · have idx : s.reg 20#5 = BitVec.ofNat 64 bit.val := counter
    have fit : bit.val < 2 ^ 64 := by have := bit.isLt; omega
    have value : (BitVec.ofNat 64 bit.val).toNat = bit.val := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
    simp (config := {decide := true}) [run, examineBit, load, scalar, Op.step, Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, idx, value,
      exponent_offset, shift_count, exponentAddress, BitVec.add_comm, BitVec.and_one_eq_setWidth_ofBool_getLsbD,
      BitVec.getLsbD_ushiftRight]
  · simp [run, examineBit, load, scalar, Op.step, Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, BitVec.add_assoc]
  · rfl
  · intro r other
    have distinct : r ≠ 5#5 := other
    simp (config := {decide := true}) [run, examineBit, load, scalar, Op.step, Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, other]
    split
    · rename_i zero
      rw [zero]
      exact (Crypto.RISCV64.reg_zero s).symm
    · simp only [if_neg distinct, if_false]

def gate (s : CPU) : CPU := skip.step (run examineBit s)

private theorem gated (s : CPU) : gate s =
    let pre := run examineBit s
    if pre.reg 5 == pre.reg 0 then {pre with pc := pre.pc + 16#64} else pre.advance 4 := rfl

attribute [local irreducible] run

@[local simp] theorem register_after_pc (s : CPU) (pc : Addr) (r : Reg) :
    ({s with pc := pc} : CPU).reg r = s.reg r := rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
theorem gate_effect (s : CPU) (bit : Fin 256) (counter : s.reg 20 = BitVec.ofNat 64 bit.val) :
    (gate s).pc = (if (s.mem.read64 (exponentAddress s bit)).getLsbD (bit.val % 64) then s.pc + 24#64 else s.pc + 36#64) ∧
      (gate s).mem = s.mem ∧ ∀ r, r ≠ 5 → (gate s).reg r = s.reg r := by
  let pre := run examineBit s
  have effects : Examined s pre bit := examine_effect s bit counter
  let high := (s.mem.read64 (exponentAddress s bit)).getLsbD (bit.val % 64)
  have fork : gate s = if high then pre.advance 4 else {pre with pc := pre.pc + 16#64} := by
    rw [gated]
    change (if pre.reg 5 == pre.reg 0 then {pre with pc := pre.pc + 16#64} else pre.advance 4) = _
    rw [effects.word, Crypto.RISCV64.reg_zero]
    change (if (BitVec.ofBool high).zeroExtend 64 == 0#64 then {pre with pc := pre.pc + 16#64} else pre.advance 4) = _
    cases high <;> rfl
  change (gate s).pc = (if high then s.pc + 24#64 else s.pc + 36#64) ∧
    (gate s).mem = s.mem ∧ ∀ r, r ≠ 5 → (gate s).reg r = s.reg r
  rw [fork]
  cases bitSet : high
  · simp only [Bool.false_eq_true, if_false]
    refine ⟨?_, effects.memory, ?_⟩
    · change pre.pc + 16#64 = s.pc + 36#64
      rw [effects.pc, BitVec.add_assoc]; rfl
    · intro r away
      rw [register_after_pc]
      exact effects.kept r away
  · simp only [if_true]
    refine ⟨?_, effects.memory, ?_⟩
    · change pre.pc + 4#64 = s.pc + 24#64
      rw [effects.pc, BitVec.add_assoc]; rfl
    · intro r away
      rw [Crypto.RISCV64.reg_advance]
      exact effects.kept r away

private theorem nonnegative (bit : Fin 256) :
    0 ≤ (BitVec.ofNat 64 bit.val + (-1#64)).toInt ↔ 0 < bit.val := by
  have all : ∀ i : Fin 256, 0 ≤ (BitVec.ofNat 64 i.val + (-1#64)).toInt ↔ 0 < i.val := by decide +kernel
  exact all bit

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
theorem latch_effect (s : CPU) (bit : Fin 256) (counter : s.reg 20 = BitVec.ofNat 64 bit.val) :
    let out := run latch s
    out.pc = (if 0 < bit.val then s.pc - 64#64 else s.pc + 6#64) ∧
      out.reg 20 = s.reg 20 - 1#64 ∧ out.mem = s.mem ∧ ∀ r, r ≠ 20 → out.reg r = s.reg r := by
  let sub := (s.advance 2).put 20 (s.reg 20 + (-1#64))
  have pc : sub.pc = s.pc + 2#64 := rfl
  have n : sub.reg 20 = s.reg 20 + (-1#64) := by simp (config := {decide := true}) [sub]
  have gate : 0 ≤ (sub.reg 20).toInt ↔ 0 < bit.val := by rw [n, counter, nonnegative]
  have out : run latch s = if 0 < bit.val then {sub with pc := sub.pc + (-66#64)} else sub.advance 4 := by
    unfold run
    change (if 0 ≤ (sub.reg 20).toInt then {sub with pc := sub.pc + (-66#64)} else sub.advance 4) = _
    by_cases more : 0 < bit.val
    · rw [if_pos (gate.mpr more), if_pos more]
    · rw [if_neg (fun a => more (gate.mp a)), if_neg more]
  have others (r : Reg) (away : r ≠ 20) : sub.reg r = s.reg r := by
    by_cases z : r = 0
    · subst r; simp only [Crypto.RISCV64.reg_zero]
    · simp only [sub, Crypto.RISCV64.reg_put, if_neg z, if_neg away, Crypto.RISCV64.reg_advance]
  have reg : sub.reg 20 = s.reg 20 - 1#64 := by rw [n, BitVec.sub_eq_add_neg]
  change (run latch s).pc = _ ∧ (run latch s).reg 20 = s.reg 20 - 1#64 ∧ (run latch s).mem = s.mem ∧
    ∀ r, r ≠ 20 → (run latch s).reg r = s.reg r
  rw [out]
  by_cases more : 0 < bit.val
  · simp only [more, if_true]
    refine ⟨?_, ?_, rfl, ?_⟩
    · change sub.pc + (-66#64) = s.pc - 64#64
      rw [pc, BitVec.add_assoc, BitVec.sub_eq_add_neg]; rfl
    · rw [register_after_pc]; exact reg
    · intro r away
      rw [register_after_pc]; exact others r away
  · simp only [more, if_false]
    refine ⟨?_, ?_, rfl, ?_⟩
    · change sub.pc + 4#64 = s.pc + 6#64
      rw [pc, BitVec.add_assoc]; rfl
    · rw [Crypto.RISCV64.reg_advance]; exact reg
    · intro r away
      rw [Crypto.RISCV64.reg_advance]; exact others r away

end Crypto.Secp256k1.ModPow.RISCV64
