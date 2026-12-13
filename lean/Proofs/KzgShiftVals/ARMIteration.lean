import Proofs.KzgShiftVals.ARMCopy

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.ARM64

open Arm64
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved instruction_register_frame)
open Crypto.Kzg.FrInverse (encodeValue encode_decodeValue)
open Crypto.Kzg.FrSub (modulus)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open EthLib.Cryptography.Bls (Fr)

def phaseSetup (returnOffset : Word) : List Instr :=
  if returnOffset = 116#64 then valueOperands else powerOperands

def phaseOffset (returnOffset : Word) : Nat :=
  if returnOffset = 116#64 then arm64ValueCall else arm64PowerCall

def phaseCopy (returnOffset : Word) : List Instr :=
  if returnOffset = 116#64 then copyValue else copyPower

structure Phase {base : Word} (start out : State) (trace : List InstructionObservation)
    (returnOffset : Word) (written scratch : Region) (expected : Nat) : Prop where
  path : LinkedExecution (imageAt base) start trace out
  cost : trace.length = (if returnOffset = 116#64 then 228 else 227)
  site : out.pc = base + returnOffset
  live : out.status = .Running
  stack : out.sp = start.sp
  registers : RegisterFrame loopRegisters start out
  value : (readLimbs out.mem written.base).value = expected
  memory : MemoryChange start.mem out.mem (fun p => written.Contains p ∨ scratch.Contains p)
  observations :
    let ops := phaseSetup returnOffset
    let site := phaseOffset returnOffset
    let ready := runDecoded ops start
    let entered := callIntoProduct site ready
    ∃ child intermediate, intermediate.sp = start.sp ∧
      intermediate.pc = base + (if returnOffset = 116#64 then 96#64 else 132#64) ∧
      decodedEvents (phaseCopy returnOffset) intermediate =
        copyTrace intermediate.pc intermediate.sp written.base (returnOffset == 116#64) ∧
      Replay (imageAt base .multiply) entered Crypto.Kzg.FrMul.ARM64.code child intermediate ∧
      (⟨entered.readReg64 .x2, 32⟩ : Region).Disjoint ⟨entered.readReg64 .x0, 32⟩ ∧
      (⟨entered.readReg64 .x2, 32⟩ : Region).Disjoint ⟨entered.readReg64 .x1, 32⟩ ∧
      trace = decodedEvents ops start ++
        ([instructionObservation (.bl (BitVec.ofInt 64 (arm64MultiplyDelta - site))) ready] ++ child ++ decodedEvents (phaseCopy returnOffset) intermediate)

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

theorem value_leaves_power {base : Word} (c : Invocation base) {s t : State} {i : Nat}
    (more : i < c.n) (writes : MemoryChange s.mem t.mem (fun p => (scalarArea c i).Contains p ∨ (localTemporary c.cpu).Contains p)) :
    readLimbs t.mem (localPower c.cpu).base = readLimbs s.mem (localPower c.cpu).base :=
  writes.read_scalar (local_valid c) (by change 32 ≤ 32; decide)
    (fun p inPower affected => affected.elim
      (fun inArray => c.stackValues p ⟨local_inside c p inPower, scalar_inside c more p inArray⟩)
      (fun inTemp => temporary_disjoint c p ⟨inTemp, inPower⟩))

theorem power_product {base : Word} {c : Invocation base} {s t : State} {i : Nat}
    (loop : LoopAt c s i) (more : i < c.n) (writes : MemoryChange s.mem t.mem (fun p => (scalarArea c i).Contains p ∨ (localTemporary c.cpu).Contains p)) :
    FrMul.referenceValue (readLimbs t.mem (localPower c.cpu).base).value (readLimbs t.mem (factorArea c.cpu).base).value =
      encodeValue (Fr.powNat (fieldFactor c) (i + 1)) := by
  rw [value_leaves_power c more writes, loop.power]
  have kept := writes.read_scalar c.factorValid (by change 32 ≤ 32; decide)
    (fun p factorOf affected => affected.elim
      (fun valueOf => c.valuesFactor p ⟨scalar_inside c more p valueOf, factorOf⟩)
      (fun inTemp => c.stackFactor p ⟨temporary_inside c p inTemp, factorOf⟩))
  rw [kept, factor_value loop]
  have canonical := encode_decodeValue (readLimbs c.cpu.mem (factorArea c.cpu).base).value c.factorCanonical
  change encodeValue (fieldFactor c) = _ at canonical
  rw [← canonical]
  exact next_power _ _

theorem value_phase {base : Word} {c : Invocation base} {s : State} {i : Nat} (loop : LoopAt c s i) (more : i < c.n) :
    ∃ trace out, Phase (base := base) (tested s) out trace 116#64 (scalarArea c i) (localTemporary c.cpu) (expectedResidue c i) := by
  let start := tested s
  let args := valueArguments start
  let call := callIntoProduct arm64ValueCall args
  have live : start.status = .Running := (tested_live s).trans loop.live
  have pc : start.pc = base + 80#64 := by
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
  have dest := fields.destination.trans (ready.destination.trans (congrArg (· + 32#64) sp))
  have left := fields.left.trans (ready.left.trans address)
  have right := fields.right.trans (ready.right.trans sp)
  obtain ⟨trace, cost, inner, path, effect, writes⟩ := execute_product c call (localTemporary c.cpu)
    (scalarArea c i) (localPower c.cpu) fields.target (fields.live.trans (ready.status.trans live)) dest left right
    (route.keeps_code (prep.keeps_code (loaded .multiply))) before
    (temporary_writable before) (readable_value before i more) (readable_power before) bounded
  let mid := product call
  have childStack : mid.sp = start.sp := effect.stack.trans (fields.stack.trans ready.stack)
  have wrapperStack : mid.sp = (localPower c.cpu).base := childStack.trans sp
  have tmp : temporary mid = localTemporary c.cpu := by
    change Region.mk (mid.sp + 32#64) 32 = _
    rw [wrapperStack]; rfl
  have childRegs := (value_setup_registers start).trans ((call_registers _ args).trans (register_subset effect.saved))
  have target : valueTarget mid = (scalarArea c i).base := by
    unfold valueTarget
    rw [show mid.readReg64 .x19 = start.readReg64 .x19 from childRegs.regs _ (by decide),
      show mid.readReg64 .x22 = start.readReg64 .x22 from childRegs.regs _ (by decide), address]
  have ambient := before.trans (writes.weaken (fun p h => Or.inl (temporary_inside c p h)))
  have grants := grants_from_regions mid (scalarArea c i) rfl (wrapperStack.symm ▸ temporary_aligned c)
    (tmp.symm ▸ temporary_readable ambient) (writable_value ambient i more)
  have copied := value_copy mid (target.symm ▸ grants)
  have copySite : mid.pc = base + BitVec.ofNat 64 96 := effect.returns.trans fields.link
  have active := effect.live.trans (fields.live.trans (ready.status.trans live))
  obtain ⟨copyEvents, copyRun, copyPath⟩ := wrapper_fragment fragments_checked.2.2.2.2.2.1 copySite
    (path.keeps_code (route.keeps_code (prep.keeps_code (loaded .shift)))) (copied.status.trans active)
  have numeric := effect.value
  rw [dest, left, right, mem] at numeric
  have outputMemory := copied.memory
  rw [target, tmp] at outputMemory
  have copiedMemory : MemoryChange mid.mem (copiedValue mid).mem (scalarArea c i).Contains := by
    rw [outputMemory]; exact write_scalar _ _ _ (scalar_valid c more)
  have cells : call.mem = start.mem := fields.memory.trans ready.memory
  refine ⟨setup ++ ([_] ++ trace ++ copyEvents), copiedValue mid,
    ⟨prep.append (route.append (path.append copyPath)), ?_, ?_, copied.status.trans active,
      copied.stack.trans childStack, childRegs.trans (copy_value_registers mid), ?_, ?_, ?_⟩⟩
  · simp only [List.length_append, List.length_singleton, setupCost, cost, copyRun.event_count]
    decide +kernel
  · rw [copied.pc, copySite, BitVec.add_assoc]; rfl
  · rw [outputMemory, read_written]
    exact numeric.trans (value_product loop more)
  · exact (memory_source cells writes).weaken (fun _ h => Or.inr h) |>.trans
      (copiedMemory.weaken (fun _ h => Or.inl h))
  · refine ⟨trace, mid, childStack, copySite, ?_, inner, ?_, ?_, ?_⟩
    · exact (value_copy_events mid (target.symm ▸ grants)).trans
        (congrArg (fun dst => copyTrace mid.pc mid.sp dst true) target)
    · change (⟨call.readReg64 .x2, 32⟩ : Region).Disjoint ⟨call.readReg64 .x0, 32⟩
      rw [dest, left]
      exact fun p h => c.stackValues p ⟨temporary_inside c p h.1, scalar_inside c more p h.2⟩
    · change (⟨call.readReg64 .x2, 32⟩ : Region).Disjoint ⟨call.readReg64 .x1, 32⟩
      rw [dest, right]
      exact temporary_disjoint c
    · rw [setupReplay.decoded_events, copyRun.decoded_events]
      rfl

theorem power_phase {base : Word} {c : Invocation base} {s t : State} {i : Nat} {prev : List InstructionObservation}
    (loop : LoopAt c s i) (more : i < c.n)
    (previous : Phase (base := base) (tested s) t prev 116#64 (scalarArea c i) (localTemporary c.cpu) (expectedResidue c i))
    (loaded : ∀ tag, (imageAt base tag).CodeLoaded t.mem) :
    ∃ trace out, Phase (base := base) t out trace 148#64 (localPower c.cpu) (localTemporary c.cpu) (encodeValue (Fr.powNat (fieldFactor c) (i + 1))) := by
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
  have writes : MemoryChange s.mem t.mem (fun p => (scalarArea c i).Contains p ∨ (localTemporary c.cpu).Contains p) := tested_memory s ▸ previous.memory
  have combined := loop.memory.trans (writes.weaken (fun p h => h.elim (fun h => Or.inr (scalar_inside c more p h)) (fun h => Or.inl (temporary_inside c p h))))
  have ambient := keep_call_memory c combined cells
  have valueFactor := ambient.read_scalar c.factorValid (by change 32 ≤ 32; decide) (factor_untouched c)
  have bounded : (readLimbs call.mem (factorArea c.cpu).base).value < Crypto.Kzg.FrSub.modulus :=
    (congrArg Crypto.P256.ModAdd.Words.value valueFactor).symm ▸ c.factorCanonical
  have dest := fields.destination.trans (ready.destination.trans (congrArg (· + 32#64) stack))
  have left := fields.left.trans (ready.left.trans stack)
  have right := fields.right.trans (ready.right.trans factor)
  obtain ⟨trace, cost, inner, path, effect, changePower⟩ := execute_product c call (localTemporary c.cpu)
    (localPower c.cpu) (factorArea c.cpu) fields.target (fields.live.trans (ready.status.trans previous.live)) dest left right
    (route.keeps_code (prep.keeps_code (loaded .multiply))) ambient
    (temporary_writable ambient) (readable_power ambient) (readable_factor ambient) bounded
  let mid := product call
  have childStack : mid.sp = t.sp := effect.stack.trans (fields.stack.trans ready.stack)
  have wrapperStack : mid.sp = (localPower c.cpu).base := childStack.trans stack
  have tmp : temporary mid = localTemporary c.cpu := by
    change Region.mk (mid.sp + 32#64) 32 = _
    rw [wrapperStack]; rfl
  have after := ambient.trans (changePower.weaken (fun p h => Or.inl (temporary_inside c p h)))
  have grants := grants_from_regions mid (localPower c.cpu) rfl (wrapperStack.symm ▸ temporary_aligned c)
    (tmp.symm ▸ temporary_readable after) (writable_power after)
  have copied := power_copy mid (wrapperStack.symm ▸ grants)
  have copySite : mid.pc = base + BitVec.ofNat 64 132 := effect.returns.trans fields.link
  have active := effect.live.trans (fields.live.trans (ready.status.trans previous.live))
  obtain ⟨copyEvents, copyRun, copyPath⟩ := wrapper_fragment fragments_checked.2.2.2.2.2.2.2.2.1 copySite
    (path.keeps_code (route.keeps_code (prep.keeps_code (loaded .shift)))) (copied.status.trans active)
  have numeric := effect.value
  rw [dest, left, right, cells] at numeric
  have outputMemory := copied.memory
  rw [wrapperStack, tmp] at outputMemory
  have copiedMemory : MemoryChange mid.mem (copiedPower mid).mem (localPower c.cpu).Contains := by
    rw [outputMemory]; exact write_scalar _ _ _ (local_valid c)
  refine ⟨setup ++ ([_] ++ trace ++ copyEvents), copiedPower mid,
    ⟨prep.append (route.append (path.append copyPath)), ?_, ?_, copied.status.trans active,
      copied.stack.trans childStack, ?_, ?_, ?_, ?_⟩⟩
  · simp only [List.length_append, List.length_singleton, setupCost, cost, copyRun.event_count]
    decide +kernel
  · rw [copied.pc, copySite, BitVec.add_assoc]; rfl
  · exact (power_setup_registers t).trans ((call_registers _ args).trans
      ((register_subset effect.saved).trans (copy_power_registers mid)))
  · rw [outputMemory, read_written]
    exact numeric.trans (power_product loop more writes)
  · exact (memory_source cells changePower).weaken (fun _ h => Or.inr h) |>.trans
      (copiedMemory.weaken (fun _ h => Or.inl h))
  · refine ⟨trace, mid, childStack, copySite, ?_, inner, ?_, ?_, ?_⟩
    · exact (power_copy_events mid (wrapperStack.symm ▸ grants)).trans
        (congrArg (fun dst => copyTrace mid.pc mid.sp dst false) wrapperStack)
    · change (⟨call.readReg64 .x2, 32⟩ : Region).Disjoint ⟨call.readReg64 .x0, 32⟩
      rw [dest, left]
      exact temporary_disjoint c
    · change (⟨call.readReg64 .x2, 32⟩ : Region).Disjoint ⟨call.readReg64 .x1, 32⟩
      rw [dest, right]
      exact fun p h => c.stackFactor p ⟨temporary_inside c p h.1, h.2⟩
    · rw [setupReplay.decoded_events, copyRun.decoded_events]
      rfl

end Crypto.Kzg.ShiftVals.ARM64
