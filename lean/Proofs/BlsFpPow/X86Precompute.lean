import Proofs.BlsFpPow.X86TableSeeds

namespace Crypto.BlsFpPow.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.BlsFp6Mul (fromFp toFp fromFp_toFp)
open Crypto.BlsFpNeg (Words modulus)
open EthLib.Cryptography.Bls (Fp)

def Native.ofWrapper {base : Val} {a : Authority} {s t : Cpu} {events : List Event}
    (before : WrapperReplay base a s events t) : Native base a s events t := by
  simpa only [List.append_nil] using Native.wrapper before (.done t)

structure TableFrame {base : Val} (c : Invocation base) (s : Cpu) : Prop where
  stack : s.regs.get .rsp = localStack c.cpu
  active : s.ms = none
  output : s.regs.get .rbx = (outputArea c.cpu).base
  exponent : s.regs.get .rbp = (exponentArea c.cpu).base
  external : OutsideFrame c.cpu s.mem
  saved : SavedIntact c.cpu s.mem

def digitSlot (i : Fin 16) : Slot := ⟨i.val + 1, by have := i.isLt; omega⟩

def fpInput {base : Val} (c : Invocation base) : Fp :=
  toFp (Crypto.BlsFpMul.X86_64.readLimbs c.cpu.mem (baseArea c.cpu).base).value

def tableValue {base : Val} (c : Invocation base) (i : Nat) : Nat :=
  fromFp (Fp.powNat (fpInput c) i)

structure TableAt {base : Val} (c : Invocation base) (s : Cpu) (n : Nat) : Prop where
  frame : TableFrame c s
  index : s.regs.get .r12 = BitVec.ofNat 64 n
  cursor : s.regs.get .r13 = tableAddressAt (s.regs.get .rsp) n
  pc : s.rip = base + (if n < 16 then 187#64 else 218#64)
  entries : ∀ i : Fin 16, i.val < n → (slotWords c.cpu s (digitSlot i)).value = tableValue c i.val

theorem digit_slot (s : Cpu) (i : Fin 16) :
    (slot s (digitSlot i)).base = tableAddressAt (localStack s) i.val := by
  rw [slot_address]
  congr 2
  change 48 * (i.val + 1) = 48 + 48 * i.val
  omega

theorem fp_power_one (a : Fp) : Fp.powNat a 1 = a := by
  apply EthLib.Cryptography.Montgomery.toZMod_injective
  rw [show Fp.powNat a 1 = a ^ (1 : Nat) from rfl, EthLib.Cryptography.Montgomery.toZMod_pow, pow_one]

private theorem table_one {base : Val} (c : Invocation base) : tableValue c 1 =
    (Crypto.BlsFpMul.X86_64.readLimbs c.cpu.mem (baseArea c.cpu).base).value := by
  rw [tableValue, fp_power_one, fpInput, fromFp_toFp, Nat.mod_eq_of_lt c.canonicalInput]

theorem table_zero {base : Val} (c : Invocation base) : tableValue c 0 = montgomeryOne := by
  rw [tableValue, power_zero, encoded_one]

private theorem init_grants (a : Authority) (s : Cpu) : DataGrants a tableInit s :=
  ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

def tableStart (s : Cpu) : Cpu := execute tableInit (seeded s)

def tableStartEvents (s : Cpu) : List Event :=
  seedEvents s ++ publicEvents tableInit (seeded s)

theorem table_start_exact {base : Val} (c : Invocation base) :
    Native base c.authority c.cpu (tableStartEvents c.cpu) (tableStart c.cpu) ∧ TableAt c (tableStart c.cpu) 2 := by
  let s := seeded c.cpu
  obtain ⟨front, pc, live, stack, dst, exponent, one, origin⟩ := seed_prefix_exact c
  have ⟨outside, fixedOne, fixedInput, saved⟩ := seed_memory c one origin
  have initialized := table_init s live
  have setup := replay_fragment_events argument_sites.1 pc (front.keeps_code c.wrapperRights c.image)
    c.wrapperRights (init_grants c.authority s) initialized.active
  refine ⟨Native.ofWrapper (front.append setup), ⟨⟨initialized.stack.trans stack, initialized.active,
    (initialized.kept .rbx (by decide) (by decide)).trans dst,
    (initialized.kept .rbp (by decide) (by decide)).trans exponent, ?_, ?_⟩, initialized.index, ?_, ?_, ?_⟩⟩
  · change OutsideFrame c.cpu (execute tableInit s).mem
    rw [initialized.memory]
    exact outside
  · change SavedIntact c.cpu (execute tableInit s).mem
    rw [initialized.memory]
    exact saved
  · rw [tableStart, initialized.cursor, initialized.stack]
  · rw [tableStart, initialized.pc, pc, BitVec.add_assoc]
    rfl
  · intro i small
    change (Crypto.BlsFpMul.X86_64.readLimbs (execute tableInit s).mem (slot c.cpu (digitSlot i)).base).value = _
    rw [initialized.memory]
    have cases : i.val = 0 ∨ i.val = 1 := by omega
    rcases cases with zero | one
    · have index : i = 0 := Fin.ext zero
      subst i
      exact fixedOne.trans (table_zero c).symm
    · have index : i = 1 := Fin.ext one
      subst i
      exact (congrArg Words.value fixedInput).trans (table_one c).symm

theorem table_start {base : Val} (c : Invocation base) :
    ∃ events, Native base c.authority c.cpu events (tableStart c.cpu) ∧ TableAt c (tableStart c.cpu) 2 := by
  obtain ⟨run, result⟩ := table_start_exact c
  exact ⟨_, run, result⟩

theorem prepare_grants (a : Authority) (s : Cpu) : DataGrants a tableArgs s :=
  ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

theorem latch_grants (a : Authority) (s : Cpu) : DataGrants a tableLatch s :=
  ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

def tableStep (s : Cpu) (base : Val) : Cpu :=
  execute tableLatch (productOutput base 0 (execute tableArgs s))

theorem prepare_operands {base : Val} (c : Invocation base) {s : Cpu}
    (i : Fin 16) (starts : 2 ≤ i.val) (current : TableAt c s i.val) :
    ProductOperands c 0 (execute tableArgs s) (digitSlot i)
      (digitSlot ⟨i.val - 1, by have := i.isLt; omega⟩) (digitSlot 1) := by
  let prev : Fin 16 := ⟨i.val - 1, by have := i.isLt; omega⟩
  have args := prepare_table s i.val (by omega) current.frame.active current.cursor
  have active : (execute tableArgs s).ms = none := args.live.trans current.frame.active
  refine product_operands c 0 (digitSlot i) (digitSlot prev) (digitSlot 1)
    active (args.stack.trans current.frame.stack) ?_ ?_ ?_ ?_ ?_
  · rw [args.output, current.frame.stack, digit_slot]
  · rw [args.left, current.frame.stack, digit_slot]
  · rw [args.right, current.frame.stack, digit_slot]
    rfl
  · rw [args.memory]
    exact current.frame.external
  · change (Crypto.BlsFpMul.X86_64.readLimbs (execute tableArgs s).mem (slot c.cpu (digitSlot 1)).base).value < _
    rw [args.memory, show (Crypto.BlsFpMul.X86_64.readLimbs s.mem (slot c.cpu (digitSlot 1)).base).value =
      tableValue c 1 from current.entries 1 (by change 1 < i.val; omega)]
    exact (Fp.powNat (fpInput c) 1).lt

end Crypto.BlsFpPow.X86_64
