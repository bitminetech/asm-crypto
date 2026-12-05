import Proofs.BlsFpPow.RISCVAccumulatorValue

namespace Crypto.BlsFpPow.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open EthLib.Cryptography.Bls (Fp)

private theorem one_slot (s : CPU) : (slot s 0).base = localBase s := by
  rw [slot_address, show BitVec.ofNat 64 (48 * (0 : Slot).val) = 0#64 from rfl, BitVec.add_zero]

set_option maxRecDepth 16000 in
theorem accumulator_operands {base : Addr} (c : Invocation base) {s t : CPU} {power : Nat}
    (current : Accumulator c s power) (site : Site) (right : Slot) {address : Addr} {len : Nat}
    (setup : RoundArguments s t address len) (rightAddress : address = (slot c.cpu right).base) :
    ProductOperands c site t 0 0 right ∧ Accumulator c t power := by
  have frame := current.frame.pure setup.stack setup.output setup.exponent setup.memory
  have stackSlot : s.reg 2#5 = (slot c.cpu 0).base := current.frame.work.stack.trans (one_slot c.cpu).symm
  exact ⟨⟨frame.work, setup.dest.trans stackSlot, setup.left.trans stackSlot, setup.right.trans rightAddress⟩,
    current.move frame setup.memory⟩

set_option maxRecDepth 16000 in
theorem accumulator_call_exact {base : Addr} (c : Invocation base) {s t : CPU} {power factor : Nat} {events : List (List Access)}
    (current : Accumulator c s power) (site : Site) (right : Slot) {address : Addr} {len : Nat}
    (setup : RoundArguments s t address len) (rightAddress : address = (slot c.cpu right).base)
    (rhs : (slotWords c.cpu s right).value = tableValue c factor)
    (before : Serial base s events t) (pc : t.pc = callAddress base site) (images : Images base s) :
    Native base s (events ++ productEvents base site t) (childOutput base site t) ∧ Accumulator c (childOutput base site t) (power + factor) ∧
      (childOutput base site t).pc = returnAddress base site ∧ (childOutput base site t).reg 19#5 = s.reg 19#5 := by
  obtain ⟨args, incoming⟩ := accumulator_operands c current site right setup rightAddress
  have word : (slotWords c.cpu t right).value = tableValue c factor := by simpa only [slotWords, setup.memory] using rhs
  have canon : @RightCanonical base c t right := by
    change (slotWords c.cpu t right).value < Crypto.BlsFpNeg.modulus
    rw [word]
    exact (Fp.powNat (inputFp c) factor).lt
  obtain ⟨_, path, frame, res⟩ := product_stage_exact c site args canon incoming.frame pc (images.wrapper_run before)
  have carry := product_keeps_lanes c site args res
  exact ⟨(Native.ofWrapper before).append path,
    incoming.product args frame res word, product_return_pc c site res, carry.2.2.2.1.trans setup.index⟩

set_option maxRecDepth 16000 in
theorem accumulator_call {base : Addr} (c : Invocation base) {s t : CPU} {power factor : Nat} {events : List (List Access)}
    (current : Accumulator c s power) (site : Site) (right : Slot) {address : Addr} {len : Nat}
    (setup : RoundArguments s t address len) (rightAddress : address = (slot c.cpu right).base)
    (rhs : (slotWords c.cpu s right).value = tableValue c factor)
    (before : Serial base s events t) (pc : t.pc = callAddress base site) (images : Images base s) :
    ∃ allEvents, allEvents.length = events.length + (Crypto.BlsFpMul.RISCV64.code.length + 1) ∧
      Native base s allEvents (childOutput base site t) ∧ Accumulator c (childOutput base site t) (power + factor) ∧
      (childOutput base site t).pc = returnAddress base site ∧ (childOutput base site t).reg 19#5 = s.reg 19#5 := by
  obtain ⟨run, result⟩ := accumulator_call_exact c current site right setup rightAddress rhs before pc images
  exact ⟨_, by rw [List.length_append, product_count], run, result⟩

set_option maxRecDepth 16000 in
theorem square_accumulator {base : Addr} (c : Invocation base) {s : CPU} (site : SquareSite) (power : Nat)
    (current : Accumulator c s power) (pc : s.pc = base + BitVec.ofNat 64 (squareOffset site)) (images : Images base s) :
    ∃ events, events.length = Crypto.BlsFpMul.RISCV64.code.length + 4 ∧
      Native base s events (childOutput base (squareCall site) (execute squareArgs s)) ∧
      Accumulator c (childOutput base (squareCall site) (execute squareArgs s)) (power * 2) ∧
      (childOutput base (squareCall site) (execute squareArgs s)).pc = base + BitVec.ofNat 64 (squareOffset site + 10) ∧
      (childOutput base (squareCall site) (execute squareArgs s)).reg 19#5 = s.reg 19#5 := by
  have ⟨_, offset, finish⟩ := accumulator_layout.2.2.2.2 site
  have moving := square_pointers s
  have atEdge : (execute squareArgs s).pc = callAddress base (squareCall site) := by
    rw [moving.pc, pc, BitVec.add_assoc, ← BitVec.ofNat_add, offset]
    rfl
  have dest : s.reg 2#5 = (slot c.cpu 0).base := current.frame.work.stack.trans (one_slot c.cpu).symm
  obtain ⟨events, size, path, found, ret, index⟩ := accumulator_call c current (squareCall site) 0 moving dest current.value
    (square_args_path c site pc images) atEdge images
  refine ⟨events, ?_, path, by simpa only [Nat.mul_two] using found, ?_, index⟩
  · rw [size]
    change 3 + (Crypto.BlsFpMul.RISCV64.code.length + 1) = _
    omega
  · rw [ret, returnAddress, callAddress, BitVec.add_assoc, ← show BitVec.ofNat 64 4 = 4#64 from rfl, ← BitVec.ofNat_add, finish]

set_option maxRecDepth 16000 in
theorem multiply_accumulator {base : Addr} (c : Invocation base) {s : CPU} (power : Nat) (i : Fin 16)
    (current : Accumulator c s power) (digit : s.reg 21#5 = BitVec.ofNat 64 i.val)
    (pc : s.pc = base + BitVec.ofNat 64 340) (images : Images base s) :
    ∃ events, events.length = Crypto.BlsFpMul.RISCV64.code.length + 7 ∧
      Native base s events (childOutput base 5 (execute multiplyArgs s)) ∧
      Accumulator c (childOutput base 5 (execute multiplyArgs s)) (power + i.val) ∧
      (childOutput base 5 (execute multiplyArgs s)).pc = base + 364#64 ∧
      (childOutput base 5 (execute multiplyArgs s)).reg 19#5 = s.reg 19#5 := by
  have moving := multiply_pointers s i digit
  have atEdge : (execute multiplyArgs s).pc = callAddress base 5 := by
    rw [moving.pc, pc, BitVec.add_assoc]
    rfl
  have dest : tableAddress s i.val = (slot c.cpu (digitSlot i)).base := by
    rw [tableAddress, current.frame.work.stack, slot_address]
    rfl
  obtain ⟨events, size, path, found, ret, index⟩ := accumulator_call c current 5 (digitSlot i) moving dest
    (current.entries i) (multiply_args_path c pc images) atEdge images
  refine ⟨events, ?_, path, found, ?_, index⟩
  · rw [size]
    change 6 + (Crypto.BlsFpMul.RISCV64.code.length + 1) = _
    omega
  · rw [ret, returnAddress, callAddress, BitVec.add_assoc]
    rfl

end Crypto.BlsFpPow.RISCV64
