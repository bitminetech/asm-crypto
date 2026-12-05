import Proofs.BlsFpPow.ARMSquare

namespace Crypto.BlsFpPow.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Poly1305.ARM64 (run_append)
open EthLib.Cryptography.Bls (Fp)

private theorem arg_registers (s : State) :
    RegisterFrame keepCallers s (runDecoded (selectIndex ++ multiplyPointers) s) :=
  decoded_register_frame _ _ _ (by decide +kernel)

def digitArguments (s : State) : State := runDecoded multiplyPointers (runDecoded selectIndex s)

theorem digit_arguments (s : State) : runDecoded (selectIndex ++ multiplyPointers) s = digitArguments s := by
  rw [run_append]
  rfl

set_option maxRecDepth 15000 in
theorem digit_slot_operation {base : Word} (c : Invocation base) {s : State} {n : Nat}
    (a : Accumulator c s n) (i : Fin 16) (index : s.readReg64 .x22 = BitVec.ofNat 64 i.val) :
    SlotOperation c (digitArguments s) 0 0 (tableSlot i) := by
  let offset := runDecoded selectIndex s
  have selected := select_index s i.val index
  have load := multiply_pointers offset (tableOffset i.val) selected.offset
  have readyMemory : (digitArguments s).mem = s.mem := load.memory.trans selected.memory
  have readyStack : (digitArguments s).sp = s.sp := load.stack.trans selected.stack
  have one : offset.sp = (slot c.cpu 0).base := selected.stack.trans
    (a.frame.working.stack.trans (slot_zero c).symm)
  refine ⟨a.frame.working.move readyMemory readyStack, load.destination.trans one, load.first.trans one, ?_, ?_⟩
  · change (runDecoded multiplyPointers offset).readReg64 .x2 = _
    rw [load.second, selected.stack, a.frame.working.stack]
    exact (slot_table c.cpu i).symm
  · change (readWords (digitArguments s).mem (slot c.cpu (tableSlot i)).base).value < _
    rw [readyMemory, a.entries i]
    exact (Fp.powNat (fpInput c) i.val).lt

def digitProductState (s : State) : State := MulSite.product.result (digitArguments s)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 6500000 in
theorem multiply_digit_exact {base : Word} (c : Invocation base) {s : State} {n : Nat}
    (a : Accumulator c s n) (i : Fin 16) (index : s.readReg64 .x22 = BitVec.ofNat 64 i.val)
    (pc : s.pc = base + 368#64) (wrapper : (imageAt base .wrapper).CodeLoaded s.mem)
    (multiply : (imageAt base .product).CodeLoaded s.mem) :
    ∃ events, LinkedExecution (imageAt base) s events (digitProductState s) ∧
      Accumulator c (digitProductState s) (n + i.val) ∧
      (digitProductState s).pc = base + 396#64 ∧ (digitProductState s).readReg64 .x21 = s.readReg64 .x21 := by
  let offset := runDecoded selectIndex s
  let ready := digitArguments s
  have selected := select_index s i.val index
  have load := multiply_pointers offset (tableOffset i.val) selected.offset
  have prep : runDecoded (selectIndex ++ multiplyPointers) s = ready := digit_arguments s
  have readyMemory : ready.mem = s.mem := load.memory.trans selected.memory
  have readyLive : ready.status = .Running := load.live.trans (selected.status.trans a.frame.active)
  have targetPC : ready.pc = base + BitVec.ofNat 64 MulSite.product.offset := by
    change (runDecoded multiplyPointers offset).pc = _
    rw [load.pc, selected.pc, pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have bytes : Checked 368 (selectIndex ++ multiplyPointers) := by decide +kernel
  obtain ⟨_, _, linkedArgs⟩ := wrapper_fragment bytes pc wrapper (prep.symm ▸ readyLive)
  rw [prep] at linkedArgs
  have regs := arg_registers s
  rw [prep] at regs
  have operands := digit_slot_operation c a i index
  have work := operands.memory
  have first := operands.destination
  obtain ⟨_, _, body, product⟩ := execute_product c .product operands
    targetPC readyLive (linkedArgs.keeps_code wrapper) (linkedArgs.keeps_code multiply)
  have saved := (a.frame.saved.same readyMemory).product work 0 product.native first
  refine ⟨_, linkedArgs.append body,
    ⟨⟨?_, saved, product.native.status.trans readyLive,
      product.native.dst.trans ((regs.regs 19#5 (by decide)).trans a.frame.destination),
      product.native.exponent.trans ((regs.regs 20#5 (by decide)).trans a.frame.exponent)⟩, ?_, ?_⟩,
    ?_, product.native.index.trans (regs.regs 21#5 (by decide))⟩
  · refine ⟨product.native.stack.trans work.stack, product.held, ?_, ?_⟩
    · intro addr size grant
      exact linked_keeps_read body addr size (work.readable addr size grant)
    · intro addr size
      exact (linked_keeps_write body addr size).trans (work.writable addr size)
  · intro j
    change (readWords (MulSite.product.result (digitArguments s)).mem (slot c.cpu (tableSlot j)).base).value = _
    rw [product.other _ (accumulator_apart c j), readyMemory]
    exact a.entries j
  · change (readWords (MulSite.product.result (digitArguments s)).mem (slot c.cpu 0).base).value = _
    rw [product.value, readyMemory, a.value, a.entries i]
    exact table_product c n i.val
  · change (MulSite.product.result (digitArguments s)).pc = _
    rw [product.native.pc, targetPC, BitVec.add_assoc]
    rfl

theorem multiply_digit {base : Word} (c : Invocation base) {s : State} {n : Nat}
    (a : Accumulator c s n) (i : Fin 16) (index : s.readReg64 .x22 = BitVec.ofNat 64 i.val)
    (pc : s.pc = base + 368#64) (wrapper : (imageAt base .wrapper).CodeLoaded s.mem)
    (multiply : (imageAt base .product).CodeLoaded s.mem) :
    ∃ out events, LinkedExecution (imageAt base) s events out ∧ Accumulator c out (n + i.val) ∧
      out.pc = base + 396#64 ∧ out.readReg64 .x21 = s.readReg64 .x21 :=
  ⟨digitProductState s, multiply_digit_exact c a i index pc wrapper multiply⟩

end Crypto.BlsFpPow.ARM64
