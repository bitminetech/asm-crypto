import Proofs.KzgShiftVals.ARMChild

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.ARM64

open Arm64
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved instruction_register_frame)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open EthLib.Cryptography.Bls (Fr)

def phaseSetup (returnOffset : Word) : List Instr :=
  if returnOffset = 100#64 then valueOperands else powerOperands

def phaseOffset (returnOffset : Word) : Nat :=
  if returnOffset = 100#64 then arm64ValueCall else arm64PowerCall

structure Phase {base : Word} (start out : State) (trace : List InstructionObservation)
    (returnOffset : Word) (written : Region) (expected : Nat) : Prop where
  path : LinkedExecution (imageAt base) start trace out
  cost : trace.length = 222
  site : out.pc = base + returnOffset
  live : out.status = .Running
  stack : out.sp = start.sp
  registers : RegisterFrame loopRegisters start out
  value : (readLimbs out.mem written.base).value = expected
  memory : MemoryChange start.mem out.mem written.Contains
  observations :
    let ops := phaseSetup returnOffset
    let site := phaseOffset returnOffset
    let ready := runDecoded ops start
    let entered := callIntoProduct site ready
    ∃ child, Replay (imageAt base .multiply) entered Crypto.Kzg.FrMul.ARM64.code child out ∧
      trace = decodedEvents ops start ++
        ([instructionObservation (.bl (BitVec.ofInt 64 (arm64MultiplyDelta - site))) ready] ++ child)

private theorem register_subset {s t : State} (frame : RegisterFrame nativeSaved s t) :
    RegisterFrame loopRegisters s t := by
  refine ⟨?_, frame.vectors, frame.fpsr, frame.threadPointer⟩
  intro r keep
  simp only [loopRegisters, decide_eq_true_eq] at keep
  exact frame.regs r (by simp only [nativeSaved, decide_eq_true_eq]; omega)

private theorem call_registers (offset : Nat) (s : State) :
    RegisterFrame loopRegisters s (callIntoProduct offset s) := by
  unfold callIntoProduct
  rw [Crypto.Poly1305.ARM64.call_state]
  refine ⟨?_, rfl, rfl, rfl⟩
  intro r keep
  simp only [loopRegisters, decide_eq_true_eq] at keep
  have noLR : r ≠ 30#5 := by intro h; subst r; simp at keep
  simp [State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write, Reg.lr, noLR,
    Ne.symm noLR]

private theorem memory_source {m n out : Memory} {region : Word → Prop}
    (eq : m = n) (transition : MemoryChange m out region) : MemoryChange n out region := by
  cases eq
  exact transition

private theorem keep_call_memory {base : Word} (c : Invocation base) {s t : State}
    (before : MemoryChange c.cpu.mem s.mem (scope base c.cpu c.n).exclusive) (cells : t.mem = s.mem) :
    MemoryChange c.cpu.mem t.mem (scope base c.cpu c.n).exclusive := cells.symm ▸ before

theorem value_phase {base : Word} {c : Invocation base} {s : State} {i : Nat} (loop : LoopAt c s i) (more : i < c.n) :
    ∃ trace out, Phase (base := base) (tested s) out trace 100#64 (scalarArea c i) (expectedResidue c i) := by
  let start := tested s
  let args := valueArguments start
  let call := callIntoProduct arm64ValueCall args
  have live : start.status = .Running := (tested_live s).trans loop.live
  have pc : start.pc = base + 84#64 := by
    change (tested s).pc = _
    rw [tested_site loop, if_pos more]
  have loaded (tag : Image) : (imageAt base tag).CodeLoaded start.mem := (tested_memory s).symm ▸ loop.loaded tag
  obtain ⟨setup, setupCost, setupReplay, prep⟩ := value_setup_linked pc (loaded .shift) live
  have ready := value_arguments start
  have site : args.pc = base + BitVec.ofNat 64 arm64ValueCall := by
    rw [ready.pc, pc, BitVec.add_assoc]
    rfl
  obtain ⟨fields, route⟩ := enter_value site (prep.keeps_code (loaded .shift)) (ready.status.trans live)
  have address : start.readReg64 .x19 + (start.readReg64 .x22 <<< 5) = (scalarArea c i).base := by
    change (tested s).readReg64 .x19 + ((tested s).readReg64 .x22 <<< 5) = _
    rw [tested_register, tested_register, loop.values, loop.index, index_shift]
    rfl
  have sp : start.sp = (localPower c.cpu).base := (tested_stack s).trans loop.stack
  have mem : call.mem = s.mem := fields.memory.trans (ready.memory.trans (tested_memory s))
  have before := keep_call_memory c loop.memory mem
  have bounded : (readLimbs call.mem (localPower c.cpu).base).value < Crypto.Kzg.FrSub.modulus := by
    rw [mem]
    exact power_bound loop
  have dest := fields.destination.trans (ready.destination.trans address)
  have left := fields.left.trans (ready.left.trans address)
  have right := fields.right.trans (ready.right.trans sp)
  obtain ⟨trace, cost, inner, path, effect, writes⟩ := execute_product c call (scalarArea c i) (scalarArea c i) (localPower c.cpu)
    fields.target (fields.live.trans (ready.status.trans live)) dest left right
    (route.keeps_code (prep.keeps_code (loaded .multiply))) before
    (writable_value before i more) (readable_value before i more) (readable_power before) bounded
  have numeric := effect.value
  rw [dest, left, right, mem] at numeric
  have cells : call.mem = start.mem := fields.memory.trans ready.memory
  refine ⟨setup ++ ([_] ++ trace), product call, ⟨prep.append (route.append path), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp only [List.length_append, List.length_singleton, setupCost, cost]
  · exact effect.returns.trans fields.link
  · exact effect.live.trans (fields.live.trans (ready.status.trans live))
  · exact effect.stack.trans (fields.stack.trans ready.stack)
  · exact (value_setup_registers start).trans ((call_registers _ args).trans (register_subset effect.saved))
  · exact numeric.trans (value_product loop more)
  · exact memory_source cells writes
  · refine ⟨trace, inner, ?_⟩
    rw [setupReplay.decoded_events]
    rfl

theorem power_phase {base : Word} {c : Invocation base} {s t : State} {i : Nat} {prev : List InstructionObservation}
    (loop : LoopAt c s i) (more : i < c.n)
    (previous : Phase (base := base) (tested s) t prev 100#64 (scalarArea c i) (expectedResidue c i))
    (loaded : ∀ tag, (imageAt base tag).CodeLoaded t.mem) :
    ∃ trace out, Phase (base := base) t out trace 116#64 (localPower c.cpu) (encodeValue (Fr.powNat (fieldFactor c) (i + 1))) := by
  let args := powerArguments t
  let call := callIntoProduct arm64PowerCall args
  obtain ⟨setup, setupCost, setupReplay, prep⟩ := power_setup_linked previous.site (loaded .shift) previous.live
  have ready := power_arguments t
  have site : args.pc = base + BitVec.ofNat 64 arm64PowerCall := by
    rw [ready.pc, previous.site, BitVec.add_assoc]
    rfl
  obtain ⟨fields, route⟩ := enter_power site (prep.keeps_code (loaded .shift)) (ready.status.trans previous.live)
  have stack : t.sp = (localPower c.cpu).base := previous.stack.trans ((tested_stack s).trans loop.stack)
  have factor : t.readReg64 .x21 = (factorArea c.cpu).base :=
    (previous.registers.regs 21#5 (by decide +kernel)).trans ((tested_register s .x21).trans loop.factor)
  have cells : call.mem = t.mem := fields.memory.trans ready.memory
  have writes : MemoryChange s.mem t.mem (scalarArea c i).Contains := tested_memory s ▸ previous.memory
  have combined := loop.memory.trans (writes.weaken (fun p h => Or.inr (scalar_inside c more p h)))
  have ambient := keep_call_memory c combined cells
  have valueFactor := ambient.read_scalar c.factorValid (by change 32 ≤ 32; decide) (factor_untouched c)
  have bounded : (readLimbs call.mem (factorArea c.cpu).base).value < Crypto.Kzg.FrSub.modulus :=
    (congrArg Crypto.P256.ModAdd.Words.value valueFactor).symm ▸ c.factorCanonical
  have dest := fields.destination.trans (ready.destination.trans stack)
  have left := fields.left.trans (ready.left.trans stack)
  have right := fields.right.trans (ready.right.trans factor)
  obtain ⟨trace, cost, inner, path, effect, changePower⟩ := execute_product c call (localPower c.cpu) (localPower c.cpu)
    (factorArea c.cpu) fields.target (fields.live.trans (ready.status.trans previous.live)) dest left right
    (route.keeps_code (prep.keeps_code (loaded .multiply))) ambient
    (writable_power ambient) (readable_power ambient) (readable_factor ambient) bounded
  have numeric := effect.value
  rw [dest, left, right, cells] at numeric
  refine ⟨setup ++ ([_] ++ trace), product call, ⟨prep.append (route.append path), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp only [List.length_append, List.length_singleton, setupCost, cost]
  · exact effect.returns.trans fields.link
  · exact effect.live.trans (fields.live.trans (ready.status.trans previous.live))
  · exact effect.stack.trans (fields.stack.trans ready.stack)
  · exact (power_setup_registers t).trans ((call_registers _ args).trans (register_subset effect.saved))
  · exact numeric.trans (power_product loop more writes)
  · exact memory_source cells changePower
  · refine ⟨trace, inner, ?_⟩
    rw [setupReplay.decoded_events]
    rfl

end Crypto.Kzg.ShiftVals.ARM64
