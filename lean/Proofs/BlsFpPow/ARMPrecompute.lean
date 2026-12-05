import Proofs.BlsFpPow.ARMSeeds

namespace Crypto.BlsFpPow.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpMul (referenceValue)
open Crypto.BlsFpMul.ARM64 (tableInput)
open Crypto.BlsFp6Mul (fromFp toFp fromFp_toFp)
open EthLib.Cryptography.Bls (Fp)

def tableSlot (i : Fin 16) : Slot := ⟨i.val + 1, by have := i.isLt; omega⟩

def fpInput {base : Word} (c : Invocation base) : Fp :=
  toFp (tableInput c.cpu.mem (inputArea c.cpu).base).value

def tableValue {base : Word} (c : Invocation base) (i : Nat) : Nat :=
  fromFp (Fp.powNat (fpInput c) i)

structure TableAt {base : Word} (c : Invocation base) (s : State) (count : Nat) : Prop where
  frame : SeedFrame c s
  index : TablePosition s count
  pc : s.pc = base + (if count < 16 then 116#64 else 148#64)
  entries : ∀ i : Fin 16, i.val < count →
    (readWords s.mem (slot c.cpu (tableSlot i)).base).value = tableValue c i.val

def tableRegisters (r : Nat) : Bool := decide (r = 19 ∨ r = 20 ∨ r = 22 ∨ r = 23)

theorem prepare_keeps (s : State) :
    RegisterFrame tableRegisters s (runDecoded tableArgs s) :=
  decoded_register_frame _ _ _ (by decide +kernel)

private theorem latch_keeps (s : State) : RegisterFrame keepArguments s (runDecoded tableUpdate s) :=
  decoded_register_frame _ _ _ (by decide +kernel)

private theorem initialize_keeps (s : State) : RegisterFrame keepArguments s (runDecoded tableInit s) :=
  decoded_register_frame _ _ _ (by decide +kernel)

private theorem fp_power_one (a : Fp) : Fp.powNat a 1 = a := by
  apply EthLib.Cryptography.Montgomery.toZMod_injective
  rw [show Fp.powNat a 1 = a ^ (1 : Nat) from rfl, EthLib.Cryptography.Montgomery.toZMod_pow, pow_one]

private theorem value_one {base : Word} (c : Invocation base) : tableValue c 1 =
    (tableInput c.cpu.mem (inputArea c.cpu).base).value := by
  rw [tableValue, fp_power_one, fpInput, fromFp_toFp, Nat.mod_eq_of_lt c.canonical]

private theorem value_zero {base : Word} (c : Invocation base) : tableValue c 0 = montgomeryOne := by
  rw [tableValue, power_zero, encoded_one]

def beginTableState (s : State) : State := runDecoded tableInit (tableSeedsState s)

set_option maxRecDepth 16000 in
theorem begin_precompute_exact {base : Word} (c : Invocation base) :
    ∃ events, LinkedExecution (imageAt base) c.cpu events (beginTableState c.cpu) ∧ TableAt c (beginTableState c.cpu) 2 := by
  let s := tableSeedsState c.cpu
  obtain ⟨_, entered, seeds⟩ := seed_table_exact c
  let out := runDecoded tableInit s
  obtain ⟨position, pc, stack, memory, status⟩ := begin_table s
  have active : out.status = .Running := status.trans seeds.frame.active
  have bytes : Checked 108 tableInit := by decide +kernel
  obtain ⟨_, _, tableStart⟩ := wrapper_fragment bytes seeds.pc (entered.keeps_code c.wrapperLoaded) active
  have combined := entered.append tableStart
  have regs := initialize_keeps s
  refine ⟨_, combined, ⟨⟨seeds.frame.working.move memory stack, seeds.frame.saved.same memory, active,
    (regs.regs 19#5 (by decide)).trans seeds.frame.destination,
    (regs.regs 20#5 (by decide)).trans seeds.frame.exponent⟩, position, ?_, ?_⟩⟩
  · change (runDecoded tableInit s).pc = base + 116#64
    rw [pc, seeds.pc, BitVec.add_assoc]
    rfl
  · intro i before2
    change (readWords (runDecoded tableInit s).mem (slot c.cpu (tableSlot i)).base).value = _
    rw [memory]
    have isSeed : i.val = 0 ∨ i.val = 1 := by omega
    rcases isSeed with seed | seed
    · have same : i = 0 := Fin.ext seed
      subst i
      exact seeds.one.trans (value_zero c).symm
    · have same : i = 1 := Fin.ext seed
      subst i
      exact (congrArg Words.value seeds.input).trans (value_one c).symm

theorem begin_precompute {base : Word} (c : Invocation base) :
    ∃ out events, LinkedExecution (imageAt base) c.cpu events out ∧ TableAt c out 2 :=
  ⟨beginTableState c.cpu, begin_precompute_exact c⟩


private theorem table_values_product {base : Word} (c : Invocation base) (k : Nat) :
    referenceValue (tableValue c k) (tableValue c (1 : Fin 16).val) = tableValue c (k + 1) := by
  change referenceValue (fromFp (Fp.powNat (fpInput c) k)) (fromFp (Fp.powNat (fpInput c) 1)) = _
  rw [fp_power_one]
  exact Crypto.BlsFpPow.table_next (fpInput c) k

def tableStep (s : State) : State := runDecoded tableUpdate (MulSite.precompute.result (runDecoded tableArgs s))

set_option maxRecDepth 15000 in
theorem precompute_operands {base : Word} (c : Invocation base) {s : State} (i : Fin 16) (starts : 2 ≤ i.val)
    (current : TableAt c s i.val) :
    SlotOperation c (runDecoded tableArgs s) (tableSlot i) (tableSlot ⟨i.val - 1, by omega⟩) (tableSlot 1) := by
  let prev : Fin 16 := ⟨i.val - 1, by have := i.isLt; omega⟩
  have address := prepare_table s i.val (by omega) current.index.cursor
  refine ⟨current.frame.working.move address.memory address.stack, ?_, ?_, ?_, ?_⟩
  · rw [address.destination, current.frame.working.stack]
    exact (slot_table c.cpu i).symm
  · rw [address.first, current.frame.working.stack]
    exact (slot_table c.cpu prev).symm
  · rw [address.second, current.frame.working.stack]
    exact (slot_table c.cpu 1).symm
  · change (readWords (runDecoded tableArgs s).mem (slot c.cpu (tableSlot 1)).base).value < _
    rw [address.memory, current.entries 1 (by change 1 < i.val; omega)]
    exact (Fp.powNat (fpInput c) 1).lt

set_option maxRecDepth 20000 in
set_option maxHeartbeats 7500000 in
theorem precompute_step_exact {base : Word} (c : Invocation base) {s : State} (i : Fin 16) (starts : 2 ≤ i.val)
    (current : TableAt c s i.val)
    (wrapper : (imageAt base .wrapper).CodeLoaded s.mem) (multiply : (imageAt base .product).CodeLoaded s.mem) :
    ∃ events, LinkedExecution (imageAt base) s events (tableStep s) ∧ TableAt c (tableStep s) (i.val + 1) := by
  let previous : Fin 16 := ⟨i.val - 1, by have := i.isLt; omega⟩
  let prepared := runDecoded tableArgs s
  have address := prepare_table s i.val (by omega) current.index.cursor
  have readyPC : prepared.pc = base + BitVec.ofNat 64 MulSite.precompute.offset := by
    change (runDecoded tableArgs s).pc = _
    rw [address.pc, current.pc, if_pos i.isLt, BitVec.add_assoc]
    rfl
  have readyLive : prepared.status = .Running := address.live.trans current.frame.active
  have prepareBytes : Checked 116 tableArgs := by decide +kernel
  obtain ⟨_, _, setup⟩ := wrapper_fragment prepareBytes (by simpa only [if_pos i.isLt] using current.pc)
    wrapper readyLive
  have baseRead := current.entries (1 : Fin 16) (by change 1 < i.val; omega)
  have args := precompute_operands c i starts current
  have working := args.memory
  have dst := args.destination
  obtain ⟨_, _, called, result⟩ := execute_product c .precompute args
    readyPC readyLive (setup.keeps_code wrapper) (setup.keeps_code multiply)
  let returned := MulSite.precompute.result prepared
  have retPC : returned.pc = base + 132#64 := by
    change (MulSite.precompute.result prepared).pc = _
    rw [result.native.pc, readyPC, BitVec.add_assoc]
    rfl
  have preparedRegs := prepare_keeps s
  have retStack : returned.sp = s.sp := result.native.stack.trans address.stack
  have temporaryPosition : TablePosition returned i.val := by
    refine ⟨result.native.digit.trans ((preparedRegs.regs 22#5 (by decide)).trans current.index.index), ?_⟩
    have cursor := result.native.cursor.trans ((preparedRegs.regs 23#5 (by decide)).trans current.index.cursor)
    rwa [retStack]
  let out := runDecoded tableUpdate returned
  have after := move_table returned i temporaryPosition
  have returnLive : returned.status = .Running := result.native.status.trans readyLive
  have outLive : out.status = .Running := after.status.trans returnLive
  have linkedBefore := setup.append called
  have latchBytes : Checked 132 tableUpdate := by decide +kernel
  obtain ⟨_, _, latch⟩ := wrapper_fragment latchBytes retPC (linkedBefore.keeps_code wrapper) outLive
  have step := linkedBefore.append latch
  have savedInput := current.frame.saved.same address.memory
  have savedCall := savedInput.product working (tableSlot i) result.native dst
  refine ⟨_, step, ⟨⟨?_, savedCall.same after.memory, outLive, ?_, ?_⟩, after.position, ?_, ?_⟩⟩
  · refine ⟨after.stack.trans (retStack.trans current.frame.working.stack), ?_, ?_, ?_⟩
    · intro p outside
      change out.mem.cells p = _
      rw [after.memory]
      exact result.held p outside
    · intro a n h
      exact linked_keeps_read step a n (current.frame.working.readable a n h)
    · intro a n
      exact (linked_keeps_write step a n).trans (current.frame.working.writable a n)
  · exact ((latch_keeps returned).regs 19#5 (by decide)).trans
      (result.native.dst.trans ((preparedRegs.regs 19#5 (by decide)).trans current.frame.destination))
  · exact ((latch_keeps returned).regs 20#5 (by decide)).trans
      (result.native.exponent.trans ((preparedRegs.regs 20#5 (by decide)).trans current.frame.exponent))
  · change (runDecoded tableUpdate returned).pc = _
    rw [after.pc, retPC]
    by_cases again : i.val + 1 < 16 <;> simp only [again, if_true, if_false] <;> bv_omega
  · intro j set
    change (readWords out.mem (slot c.cpu (tableSlot j)).base).value = _
    rw [after.memory]
    by_cases same : j = i
    · subst j
      have old : previous.val < i.val := by change i.val - 1 < i.val; omega
      have product := result.value
      rw [address.memory, current.entries previous old, baseRead] at product
      have nextIndex : previous.val + 1 = i.val := Nat.sub_add_cancel (by omega : 1 ≤ i.val)
      exact product.trans ((table_values_product c previous.val).trans (congrArg (tableValue c) nextIndex))
    · have earlier : j.val < i.val := by
        have unequal : j.val ≠ i.val := fun h => same (Fin.ext h)
        omega
      have apart : (slot c.cpu (tableSlot i)).Disjoint (slot c.cpu (tableSlot j)) := fun p both =>
        slot_separated c (i := tableSlot j) (j := tableSlot i) (by change j.val + 1 < i.val + 1; omega)
          p ⟨both.2, both.1⟩
      rw [result.other _ apart, address.memory]
      exact current.entries j earlier

theorem precompute_step {base : Word} (c : Invocation base) {s : State} (i : Fin 16) (starts : 2 ≤ i.val)
    (current : TableAt c s i.val)
    (wrapper : (imageAt base .wrapper).CodeLoaded s.mem) (multiply : (imageAt base .product).CodeLoaded s.mem) :
    ∃ out events, LinkedExecution (imageAt base) s events out ∧ TableAt c out (i.val + 1) :=
  ⟨tableStep s, precompute_step_exact c i starts current wrapper multiply⟩

end Crypto.BlsFpPow.ARM64
