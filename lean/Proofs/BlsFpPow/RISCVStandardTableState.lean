import Proofs.BlsFpPow.RISCVStandardTableSeed
import Proofs.BlsFpPow.RISCVStandardProductPublic

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.BlsFpPow.RISCV64 (Op execute copyLoop runCopy Copied)

open Crypto.Baseline (Region)
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFp6Mul (toFp fromFp)
open Crypto.Poly1305.RISCV64 (loaded)
open Crypto.RISCV64.SailPort (ChunkCodePlacement)

def digitSlot (i : Fin 16) : Slot := ⟨i.val + 1, by have := i.isLt; omega⟩

def inputFp {base : Addr} (c : Invocation base) : EthLib.Cryptography.Bls.Fp :=
  toFp (readLimbs c.cpu.mem (inputArea c.cpu).base).value

def tableValue {base : Addr} (c : Invocation base) (power : Nat) : Nat :=
  fromFp (EthLib.Cryptography.Bls.Fp.powNat (inputFp c) power)

structure TableAt {base : Addr} (c : Invocation base) (s : CPU) (n : Nat) : Prop where
  frame : CallerFrame c s
  pc : s.pc = base + (if n < 16 then 128#64 else 152#64)
  index : s.reg 19#5 = BitVec.ofNat 64 n
  cursor : s.reg 20#5 = tableAddress s n
  entry : ∀ i : Fin 16, i.val < n → (slotWords c.cpu s (digitSlot i)).value = tableValue c i.val

theorem table_zero {base : Addr} (c : Invocation base) : tableValue c 0 = montgomeryOne := by
  rw [tableValue, power_zero, encoded_one]

theorem fp_power_one (a : EthLib.Cryptography.Bls.Fp) :
    EthLib.Cryptography.Bls.Fp.powNat a 1 = a := by
  apply EthLib.Cryptography.Montgomery.toZMod_injective
  rw [show EthLib.Cryptography.Bls.Fp.powNat a 1 = a ^ (1 : Nat) from rfl,
    EthLib.Cryptography.Montgomery.toZMod_pow, pow_one]

theorem table_one {base : Addr} (c : Invocation base) :
    tableValue c 1 = (readLimbs c.cpu.mem (inputArea c.cpu).base).value := by
  rw [tableValue, fp_power_one, inputFp, Crypto.BlsFp6Mul.fromFp_toFp, Nat.mod_eq_of_lt c.canonical]

set_option maxRecDepth 16000 in
theorem table_initialized {base : Addr} (c : Invocation base) {s : CPU} (seeded : Seeded c s) :
    TableAt c (execute tableInit s) 2 := by
  have init := table_init_effect s
  refine ⟨seeded.frame.pure init.stack init.output init.exponent init.memory, ?_, init.counter, ?_, ?_⟩
  · rw [init.pc, seeded.pc, BitVec.add_assoc]
    rfl
  · rw [init.cursor, tableAddress, tableAddress, init.stack]
  · intro i found
    change (readLimbs (execute tableInit s).mem (slot c.cpu (digitSlot i)).base).value = _
    rw [init.memory]
    have only : i.val = 0 ∨ i.val = 1 := by omega
    rcases only with zero | one
    · have isZero : i = 0 := Fin.ext zero
      subst i
      exact seeded.one.trans (table_zero c).symm
    · have isOne : i = 1 := Fin.ext one
      subst i
      exact (congrArg Words.value seeded.input).trans (table_one c).symm

theorem table_start {base : Addr} (c : Invocation base) :
    ∃ out events, events.length = 98 ∧ Serial base c.cpu events out ∧ TableAt c out 2 := by
  obtain ⟨s, _, count, before, seeded⟩ := table_seeds c
  have edge := table_init_path c seeded.pc (before.keeps_own_code c.wrapper c.wrapperPlacement)
    (before.keeps_placement c.wrapperPlacement)
  refine ⟨_, _, ?_, before.append edge, table_initialized c seeded⟩
  rw [List.length_append, count]
  rfl

end Crypto.BlsFpPow.RISCV64.Standard
