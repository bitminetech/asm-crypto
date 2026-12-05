import Proofs.BlsFpPow.ARMAccumulator

namespace Crypto.BlsFpPow.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)
open Crypto.BlsFpNeg.ARM64 (readWords)

inductive SquareSite where
  | first | second | third | fourth

def SquareSite.call : SquareSite → MulSite
  | .first => .square1
  | .second => .square2
  | .third => .square3
  | .fourth => .square4

def SquareSite.offset (site : SquareSite) : Nat := site.call.offset - 12

theorem SquareSite.fetched (site : SquareSite) : Checked site.offset squareArgs := by
  cases site <;> decide +kernel

def SquareSite.result (site : SquareSite) (s : State) : State :=
  site.call.result (runDecoded squareArgs s)

def keepCallers (r : Nat) : Bool := decide (r = 19 ∨ r = 20 ∨ r = 21)

theorem square_frame (s : State) : RegisterFrame keepCallers s (runDecoded squareArgs s) :=
  decoded_register_frame _ _ _ (by decide +kernel)

theorem Accumulator.after_product {base : Word} {c : Invocation base} {s prepared done : State} {n : Nat}
    (initial : Accumulator c s n) (ready : SlotOperation c prepared 0 0 0)
    (prepMemory : prepared.mem = s.mem) (prepStack : prepared.sp = s.sp)
    (prepLive : prepared.status = .Running)
    (resultReg : prepared.readReg64 .x19 = s.readReg64 .x19)
    (expReg : prepared.readReg64 .x20 = s.readReg64 .x20)
    {events : List InstructionObservation} (walk : LinkedExecution (imageAt base) prepared events done)
    {value : Crypto.BlsFpNeg.Words} (product : SlotProduct c prepared done 0 0 0 value) :
    Accumulator c done (n + n) := by
  have saved := (initial.frame.saved.same prepMemory).product ready.memory 0 product.native ready.destination
  refine ⟨⟨?_, saved, product.native.status.trans prepLive, product.native.dst.trans (resultReg.trans initial.frame.destination),
    product.native.exponent.trans (expReg.trans initial.frame.exponent)⟩, ?_, ?_⟩
  · refine ⟨product.native.stack.trans (prepStack.trans initial.frame.working.stack), product.held, ?_, ?_⟩
    · intro addr size readable
      exact linked_keeps_read walk addr size (ready.memory.readable addr size readable)
    · intro addr size
      exact (linked_keeps_write walk addr size).trans (ready.memory.writable addr size)
  · intro i
    rw [product.other _ (accumulator_apart c i), prepMemory]
    exact initial.entries i
  · rw [product.value, prepMemory, initial.value]
    exact table_product c n n

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6500000 in
theorem square_replay {base : Word} (c : Invocation base) (site : SquareSite) {s : State} {n : Nat}
    (a : Accumulator c s n) (pc : s.pc = base + BitVec.ofNat 64 site.offset)
    (wrapper : (imageAt base .wrapper).CodeLoaded s.mem) (multiply : (imageAt base .product).CodeLoaded s.mem) :
    ∃ events, LinkedExecution (imageAt base) s events (site.result s) ∧ Accumulator c (site.result s) (n + n) ∧
      (site.result s).pc = s.pc + 16#64 ∧ (site.result s).readReg64 .x21 = s.readReg64 .x21 := by
  let ready := runDecoded squareArgs s
  have args := prepare_square s
  have readyPC : ready.pc = base + BitVec.ofNat 64 site.call.offset := by
    change (runDecoded squareArgs s).pc = _
    rw [args.pc, pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    cases site <;> rfl
  have active : ready.status = .Running := args.live.trans a.frame.active
  obtain ⟨_, _, prepare⟩ := wrapper_fragment site.fetched pc wrapper active
  have work := a.frame.working.move args.memory args.stack
  have same : s.sp = (slot c.cpu 0).base := a.frame.working.stack.trans (slot_zero c).symm
  have dst := args.destination.trans same
  have fst := args.first.trans same
  have snd := args.second.trans same
  have reduced : (readWords ready.mem (slot c.cpu 0).base).value < Crypto.BlsFpNeg.modulus := by
    change (readWords (runDecoded squareArgs s).mem _).value < _
    rw [args.memory]
    exact a.reduced
  have operation : SlotOperation c ready 0 0 0 := ⟨work, dst, fst, snd, reduced⟩
  obtain ⟨_, _, path, result⟩ := execute_product c site.call operation readyPC active
    (prepare.keeps_code wrapper) (prepare.keeps_code multiply)
  have saved := square_frame s
  have after := a.after_product operation args.memory args.stack active (saved.regs 19#5 (by decide))
    (saved.regs 20#5 (by decide)) path result
  refine ⟨_, prepare.append path, after, ?_, result.native.index.trans (saved.regs 21#5 (by decide))⟩
  change (site.call.result ready).pc = _
  rw [result.native.pc, show ready.pc = s.pc + 12#64 from args.pc, BitVec.add_assoc]
  rfl

theorem square_once {base : Word} (c : Invocation base) (site : SquareSite) {s : State} {n : Nat}
    (a : Accumulator c s n) (pc : s.pc = base + BitVec.ofNat 64 site.offset)
    (wrapper : (imageAt base .wrapper).CodeLoaded s.mem) (multiply : (imageAt base .product).CodeLoaded s.mem) :
    ∃ out events, LinkedExecution (imageAt base) s events out ∧ Accumulator c out (n + n) ∧
      out.pc = s.pc + 16#64 ∧ out.readReg64 .x21 = s.readReg64 .x21 :=
  ⟨site.result s, square_replay c site a pc wrapper multiply⟩

end Crypto.BlsFpPow.ARM64
