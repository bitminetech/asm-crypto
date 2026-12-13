import Proofs.Poly1305.RISCV64AeadCalls

namespace Crypto.Poly1305.RISCV64

open Crypto.RISCV64 (CPU Reg Access Width)
open Crypto.ARM64.Imported (caller_region_read caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (copy_offset_distance)
open Crypto.HMACSHA256.ARM64 (writeWords read64_eq_of_cells writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

def sealGate : List Op :=
  [scalar (.addi 10#5 0#5 1#64) 2, scalar (.load .double 22#5 19#5 16#64) 4,
   scalar (.load .double 5#5 21#5 0#64) 4, scalar (.addi 6#5 0#5 40#64) 4,
   scalar (.branch .ltu 5#5 6#5 0xba#64) 4]

theorem seal_gate_checked : checkFragment encryptInstructions 0x26 sealGate = true := by decide +kernel

private theorem frame_word {base mode} (call : AeadInvocation base mode) (p : Word)
    (apart : ∀ i : Fin 8, ¬(aeadStack call.cpu).Contains (p + BitVec.ofNat 64 i.val)) :
    (writeWords call.cpu.mem (savedBase call.cpu) (fun i => call.cpu.reg (frameSlot i).register) 13).read64 p =
      call.cpu.mem.read64 p := by
  apply read64_eq_of_cells
  intro i
  have outside := caller_outside_delta _ call.stackExtent _ (apart i)
  change 544 ≤ _ at outside
  apply writeWords_outside
  rw [aead_saved, copy_offset_distance _ _ 432 (by omega)]
  change 104 ≤ _
  omega

private theorem text_meta_valid {base mode} (call : AeadInvocation base mode) :
    (aeadHeader (call.cpu.reg 12#5)).Valid := by
  have inside := call.extent (aeadText call.cpu call.text) (by simp [aeadInputs])
  change (call.cpu.reg 12#5).toNat + call.text.size ≤ 2 ^ 64 at inside
  change (call.cpu.reg 12#5).toNat + 24 ≤ 2 ^ 64
  obtain ⟨_, _, _, _⟩ := call.textLayout
  omega

private theorem count_field_read {base mode} (call : AeadInvocation base mode) :
    call.cpu.mem.canRead (call.cpu.reg 12#5 + 16#64) 8 = true :=
  caller_region_read _ _ (text_meta_valid call)
    (call.inputRead _ (by simp [aeadReads])) 16 8 (by change 16 + 8 ≤ 24; decide)

private theorem capacity_field_read {base mode} (call : AeadInvocation base mode) :
    call.cpu.mem.canRead (call.cpu.reg 14#5) 8 = true := by
  have valid := call.outputExtent
  change (call.cpu.reg 14#5).toNat + call.capacity ≤ 2 ^ 64 at valid
  let r : Crypto.Baseline.Region := ⟨call.cpu.reg 14#5, 8⟩
  have extent : r.Valid := by change (call.cpu.reg 14#5).toNat + 8 ≤ 2 ^ 64; have := call.capacityHeader; omega
  have grant := caller_region_read _ r extent call.capacityRead 0 8 (by change 0 + 8 ≤ 8; decide)
  simpa only [BitVec.add_zero] using grant

theorem AeadStart.read_public {base mode} (call : AeadInvocation base mode) {s} (ready : AeadStart call s) :
    textLength s = BitVec.ofNat 64 call.text.bytes.size ∧ outputCapacity s = BitVec.ofNat 64 call.capacity := by
  have apart : ∀ i : Fin 8, ¬(aeadStack call.cpu).Contains (call.cpu.reg 12#5 + 16#64 + BitVec.ofNat 64 i.val) := by
    intro i hit
    have member : aeadText call.cpu call.text ∈ aeadInputs call.cpu call.text call.aad := by simp [aeadInputs]
    have place := caller_region_contains_offset _ (call.extent _ member) (16 + i.val)
      (by change 16 + i.val < call.text.size; have := i.isLt; obtain ⟨_, _, _, _⟩ := call.textLayout; omega)
    change (aeadText call.cpu call.text).Contains (call.cpu.reg 12#5 + BitVec.ofNat 64 (16 + i.val)) at place
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at place
    exact call.stackInputs _ member _ ⟨hit, place⟩
  have away : ∀ i : Fin 8, ¬(aeadStack call.cpu).Contains (call.cpu.reg 14#5 + BitVec.ofNat 64 i.val) := by
    intro i hit
    exact call.stackOutput _ ⟨hit, caller_region_contains_offset _ call.outputExtent i.val
      (i.isLt.trans_le call.capacityHeader)⟩
  refine ⟨?_, ?_⟩
  · rw [textLength, ready.text, ready.memory]
    change (writeWords _ _ _ 13).read64 (call.cpu.reg 12#5 + 16#64) = _
    rw [frame_word call _ apart]
    exact call.textEncoding.count
  · rw [outputCapacity, ready.output, ready.memory]
    change (writeWords _ _ _ 13).read64 (call.cpu.reg 14#5) = _
    rw [frame_word call _ away]
    exact call.capacityEncoding

theorem seal_gate_data (s : CPU) :
    dataEvents sealGate s = [.read (s.reg 19#5 + 16#64) .double, .read (s.reg 21#5) .double] := by
  simp (config := {decide := true}) [sealGate, dataEvents, scalar, Op.accesses, Op.step,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem seal_gate_effect (s : CPU) :
    let out := execute sealGate s
    out.pc = s.pc + (if (outputCapacity s).toNat < 40 then 200#64 else 18#64) ∧
    out.reg 10#5 = 1#64 ∧ out.reg 5#5 = outputCapacity s ∧ out.reg 6#5 = 40#64 ∧
    out.reg 22#5 = textLength s ∧ out.mem = s.mem := by
  simp (config := {decide := true}) [sealGate, textLength, outputCapacity, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Width.load, Crypto.RISCV64.Branch.taken, BitVec.ult_eq_decide, BitVec.add_assoc,
    Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.write]
  all_goals split <;> simp_all [BitVec.add_assoc]

private theorem seal_gate_grants {base} (call : AeadInvocation base .seal) {s events}
    (prior : LinkedReplay (aeadRoutines .seal) base call.cpu events s) (ready : AeadStart call s) :
    DataGrants sealGate s := by
  apply data_grants_of_events
  rw [seal_gate_data, ready.text, ready.output]
  intro a here
  simp only [List.mem_cons, List.not_mem_nil, or_false] at here
  rcases here with rfl | rfl
  · simp only [Access.permitted, Width.bytes, beq_iff_eq, Bool.and_eq_true]
    exact ⟨aligned_add _ _ call.textAlign (by decide), prior.read_grant _ _ (count_field_read call)⟩
  · simp only [Access.permitted, Width.bytes, beq_iff_eq, Bool.and_eq_true]
    exact ⟨call.outputAlign, prior.read_grant _ _ (capacity_field_read call)⟩

theorem execute_keeps_register (ops : List Op) (s : CPU) (r : Reg)
    (unchanged : ops.all (fun i => !(i.target == some r)) = true) :
    (execute ops s).reg r = s.reg r := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at unchanged
    change (execute tail (op.step s)).reg r = _
    rw [ih _ unchanged.2, op.keeps_register s r unchanged.1]

def argumentRegisters : List Reg := [2#5, 9#5, 18#5, 19#5, 20#5, 21#5]

structure GateArguments {base mode} (call : AeadInvocation base mode) (s : CPU) : Prop where
  stack : s.reg 2#5 = aeadWorkspace call.cpu
  key : s.reg 9#5 = (aeadKey call.cpu).base
  nonce : s.reg 18#5 = (aeadNonce call.cpu).base
  text : s.reg 19#5 = (aeadText call.cpu call.text).base
  aad : s.reg 20#5 = (aeadAad call.cpu call.aad).base
  output : s.reg 21#5 = (aeadOutput call.cpu call.capacity).base

theorem GateArguments.preserved {base mode} {call : AeadInvocation base mode} {s t : CPU}
    (initial : GateArguments call s)
    (stable : ∀ r ∈ argumentRegisters, t.reg r = s.reg r) : GateArguments call t :=
  ⟨(stable _ (by decide)).trans initial.stack, (stable _ (by decide)).trans initial.key,
    (stable _ (by decide)).trans initial.nonce, (stable _ (by decide)).trans initial.text,
    (stable _ (by decide)).trans initial.aad, (stable _ (by decide)).trans initial.output⟩

private theorem AeadStart.arguments {base mode} {call : AeadInvocation base mode} {s}
    (ready : AeadStart call s) : GateArguments call s :=
  ⟨ready.stack, ready.key, ready.nonce, ready.text, ready.aad, ready.output⟩

private theorem gate_registers {ops : List Op} (s : CPU)
    (check : argumentRegisters.all (fun r => ops.all (fun i => !(i.target == some r))) = true) :
    ∀ r ∈ argumentRegisters, (execute ops s).reg r = s.reg r :=
  fun r member => execute_keeps_register _ _ r (List.all_eq_true.mp check r member)


structure SealGateTrace {base} (call : AeadInvocation base .seal) (events : List (List Access)) : Prop where
  parts : ∃ start check compare, events = start ++ check ++ compare ∧
    FragmentTrace (callerEnter 160 ++ aeadArguments) (routineAddress base .seal) [(2#5, call.cpu.reg 2#5)] start ∧
    TerminalTrace sealGate.dropLast (scalar (.branch .ltu 5#5 6#5 0xba#64) 4)
      (routineAddress base .seal + 0x26#64)
      [(19#5, (aeadText call.cpu call.text).base), (21#5, (aeadOutput call.cpu call.capacity).base)] check ∧
    (if call.capacity < 40 then compare = [] else
      TerminalTrace (capacityAgainstCount 0xb2#64).dropLast (scalar (.branch .ltu 5#5 22#5 0xb2#64) 4)
        (routineAddress base .seal + 0x38#64) [] compare)

structure OpenGateTrace {base} (call : AeadInvocation base .openPacket) (events : List (List Access)) : Prop where
  parts : ∃ start check length capacity compare, events = start ++ check ++ length ++ capacity ++ compare ∧
    FragmentTrace (callerEnter 160 ++ aeadArguments) (routineAddress base .openPacket)
      [(2#5, call.cpu.reg 2#5)] start ∧
    TerminalTrace openTagLength.dropLast (scalar (.branch .ltu 22#5 5#5 214#64) 4)
      (routineAddress base .openPacket + 0x26#64) [(19#5, (aeadText call.cpu call.text).base)] check ∧
    (if call.text.bytes.size < 16 then length = [] ∧ capacity = [] ∧ compare = [] else
      FragmentTrace openTextCount (routineAddress base .openPacket + 0x32#64) [] length ∧
      TerminalTrace (aeadCapacity 24#64 0xc6#64 2).dropLast (scalar (.branch .ltu 5#5 6#5 0xc6#64) 4)
        (routineAddress base .openPacket + 0x36#64) [(21#5, (aeadOutput call.cpu call.capacity).base)] capacity ∧
      (if call.capacity < 24 then compare = [] else
        TerminalTrace (capacityAgainstCount 0xbe#64).dropLast (scalar (.branch .ltu 5#5 22#5 0xbe#64) 4)
          (routineAddress base .openPacket + 0x42#64) [] compare))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7000000 in
theorem seal_gate_path {base} (call : AeadInvocation base .seal) :
    ∃ out events, LinkedReplay (aeadRoutines .seal) base call.cpu events out ∧ events.length ≤ 26 ∧
      out.pc = routineAddress base .seal +
        (if call.capacity < 40 + call.text.bytes.size then 0xee#64 else 0x40#64) ∧
      out.reg 10#5 = 1#64 ∧ out.reg 22#5 = BitVec.ofNat 64 call.text.bytes.size ∧
      out.mem = writeWords call.cpu.mem (savedBase call.cpu) (fun i => call.cpu.reg (frameSlot i).register) 13 ∧
      GateArguments call out ∧ SealGateTrace call events := by
  obtain ⟨s, first, prior, cost, ready, enteredTrace⟩ := aead_start call
  have member : CallRoutine.seal ∈ aeadRoutines .seal := by simp [aeadRoutines, aeadRoutine]
  have image := call.code _ member
  have code := call.codeGrants _ member
  obtain ⟨middle, pass, body⟩ := prior.fragment member seal_gate_checked ready.pc image code (seal_gate_grants call prior ready)
  let mid := execute sealGate s
  have checked : TerminalTrace sealGate.dropLast (scalar (.branch .ltu 5#5 6#5 0xba#64) 4)
      (routineAddress base .seal + 0x26#64)
      [(19#5, (aeadText call.cpu call.text).base), (21#5, (aeadOutput call.cpu call.capacity).base)] middle := by
    apply TerminalTrace.of_replay body ready.pc
    intro pair member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact ready.text
    · exact ready.output
  obtain ⟨pc, status, remaining, min, textCount, mem⟩ := seal_gate_effect s
  obtain ⟨length, capacity⟩ := ready.read_public call
  have cap : (outputCapacity s).toNat = call.capacity := by
    rw [capacity, BitVec.toNat_ofNat, Nat.mod_eq_of_lt call.capacityFits]
  have lengthFit : call.text.bytes.size < 2 ^ 64 := by
    have := call.counter
    change call.text.bytes.size ≤ (2 ^ 32 - 1) * 64 at this
    omega
  have n : (textLength s).toNat = call.text.bytes.size := by
    rw [length, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lengthFit]
  have measure : (first ++ middle).length = 24 := by
    rw [List.length_append, cost, body.event_count]
    decide
  have arguments : GateArguments call mid := ready.arguments.preserved (gate_registers s (by decide))
  rw [cap] at pc
  by_cases fail : call.capacity < 40
  · have small : call.capacity < 40 + call.text.bytes.size := by omega
    refine ⟨mid, _, pass, measure.trans_le (by decide), ?_, status, textCount.trans length, mem.trans ready.memory, arguments, ?_⟩
    · rw [pc, if_pos fail, if_pos small, ready.pc, BitVec.add_assoc]
      rfl
    · exact ⟨first, middle, [], by simp, enteredTrace, checked, by simp [fail]⟩
  have comparePC : mid.pc = routineAddress base .seal + 0x38#64 := by
    rw [pc, if_neg fail, ready.pc, BitVec.add_assoc]
    rfl
  have noData : DataGrants (capacityAgainstCount 0xb2#64) mid := by
    repeat' first | exact True.intro | exact rfl | constructor
  obtain ⟨back, full, tail⟩ := pass.fragment member gates_checked.2.2.2.1 comparePC image code noData
  obtain ⟨done, ret, count, memFinal⟩ := capacity_against_count_effect mid 0xb2#64
  have avail : (mid.reg 5#5 - mid.reg 6#5).toNat = call.capacity - 40 := by
    rw [show mid.reg 5#5 = _ from remaining, show mid.reg 6#5 = _ from min,
      word_difference_of_fit, cap]
    · rfl
    · rw [cap]
      exact Nat.le_of_not_lt fail
  have text : (mid.reg 22#5).toNat = call.text.bytes.size := by rw [show mid.reg 22#5 = _ from textCount, n]
  have small : call.capacity - 40 < call.text.bytes.size ↔ call.capacity < 40 + call.text.bytes.size := by omega
  simp only [avail, text, small] at done
  refine ⟨_, _, full, ?_, ?_, ret.trans status, count.trans (textCount.trans length), memFinal.trans (mem.trans ready.memory),
    arguments.preserved (gate_registers mid (by decide)), ?_⟩
  · rw [List.length_append, measure, tail.event_count]
    decide
  · rw [done, comparePC]
    split <;> rw [BitVec.add_assoc] <;> rfl
  · refine ⟨first, middle, back, rfl, enteredTrace, checked, ?_⟩
    rw [if_neg fail]
    exact TerminalTrace.of_replay tail comparePC (by simp)

def openGateStatus (n capacity : Nat) : Option Nat :=
  if n < 16 then some 6 else if capacity < 24 + (n - 16) then some 1 else none

private theorem read_double_grants (ops : List Op) (s : CPU) (p : Word)
    (trace : dataEvents ops s = [.read p .double])
    (aligned : p.toNat % 8 = 0) (readable : s.mem.canRead p 8 = true) : DataGrants ops s := by
  apply data_grants_of_events
  rw [trace]
  intro access member
  obtain rfl := List.mem_singleton.mp member
  simp only [Access.permitted, Width.bytes, beq_iff_eq, Bool.and_eq_true]
  exact ⟨aligned, readable⟩

private theorem tag_gate_data (s : CPU) :
    dataEvents openTagLength s = [.read (s.reg 19#5 + 16#64) .double] := by
  simp (config := {decide := true}) [openTagLength, dataEvents, scalar, Op.accesses, Op.step,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step]

private theorem open_gate_capacity_data (s : CPU) :
    dataEvents (aeadCapacity 24#64 0xc6#64 2) s = [.read (s.reg 21#5) .double] := by
  simp (config := {decide := true}) [aeadCapacity, dataEvents, scalar, Op.accesses, Op.step,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step]

structure OpenGateState {base} (call : AeadInvocation base .openPacket) (s : CPU) : Prop where
  pc : s.pc = routineAddress base .openPacket +
    (if (openGateStatus call.text.bytes.size call.capacity).isSome then 0x104#64 else 0x4a#64)
  failed : ∀ status, openGateStatus call.text.bytes.size call.capacity = some status →
    s.reg 10#5 = BitVec.ofNat 64 status
  count : openGateStatus call.text.bytes.size call.capacity = none →
    s.reg 22#5 = BitVec.ofNat 64 (call.text.bytes.size - 16)
  memory : s.mem = writeWords call.cpu.mem (savedBase call.cpu)
    (fun i => call.cpu.reg (frameSlot i).register) 13
  arguments : GateArguments call s

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8500000 in
theorem open_gate_path {base} (call : AeadInvocation base .openPacket) :
    ∃ out events, LinkedReplay (aeadRoutines .openPacket) base call.cpu events out ∧
      events.length ≤ 30 ∧ OpenGateState call out ∧ OpenGateTrace call events := by
  obtain ⟨s, first, prior, cost, ready, enteredTrace⟩ := aead_start call
  have active : CallRoutine.openPacket ∈ aeadRoutines .openPacket := by simp [aeadRoutines, aeadRoutine]
  have image := call.code _ active
  have code := call.codeGrants _ active
  let measured := execute openTagLength s
  have countGrants : DataGrants openTagLength s := by
    apply read_double_grants _ _ _ (tag_gate_data s)
    · rw [ready.text]
      exact aligned_add _ _ call.textAlign (by decide)
    · rw [ready.text]
      exact prior.read_grant _ _ (count_field_read call)
  obtain ⟨second, tested, phase⟩ := prior.fragment active gates_checked.2.2.2.2.1 ready.pc image code countGrants
  have checked : TerminalTrace openTagLength.dropLast (scalar (.branch .ltu 22#5 5#5 214#64) 4)
      (routineAddress base .openPacket + 0x26#64) [(19#5, (aeadText call.cpu call.text).base)] second := by
    apply TerminalTrace.of_replay phase ready.pc
    intro pair member
    obtain rfl := List.mem_singleton.mp member
    exact ready.text
  obtain ⟨next, status, value, sixteen, unchanged⟩ := open_tag_length_effect s
  change measured.pc = _ at next
  have memory := unchanged.trans ready.memory
  obtain ⟨length, capacity⟩ := ready.read_public call
  have fits : call.text.bytes.size < 2 ^ 64 := by
    have := call.counter
    change call.text.bytes.size - 16 ≤ (2 ^ 32 - 1) * 64 at this
    omega
  have n : (textLength s).toNat = call.text.bytes.size := by
    rw [length, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  have firstCount : (first ++ second).length = 23 := by
    rw [List.length_append, cost, phase.event_count]
    decide
  have arguments : GateArguments call measured := ready.arguments.preserved (gate_registers s (by decide))
  rw [n, ready.pc, BitVec.add_assoc] at next
  by_cases short : call.text.bytes.size < 16
  · refine ⟨measured, _, tested, firstCount.trans_le (by decide), ⟨?_, ?_, ?_, memory, arguments⟩, ?_⟩
    · simpa [openGateStatus, short] using next
    · intro answer failed
      simp only [openGateStatus, if_pos short, Option.some.injEq] at failed
      subst answer
      exact status
    · simp [openGateStatus, short]
    · exact ⟨first, second, [], [], [], by simp, enteredTrace, checked, by simp [short]⟩
  rw [if_neg short] at next
  have atCount : measured.pc = routineAddress base .openPacket + 0x32#64 := next
  have noRead : DataGrants openTextCount measured := ⟨rfl, trivial⟩
  obtain ⟨middle, counted, countRun⟩ := tested.fragment active gates_checked.2.2.2.2.2.1 atCount image code noRead
  let reduced := execute openTextCount measured
  have reducedArgs : GateArguments call reduced := arguments.preserved (gate_registers measured (by decide))
  obtain ⟨reducedCount, countPC, countMemory⟩ := open_text_count_effect measured
  have atCapacity : reduced.pc = routineAddress base .openPacket + 0x36#64 := by
    change reduced.pc = _ at countPC
    rw [countPC, atCount, BitVec.add_assoc]
    rfl
  have payload : reduced.reg 22#5 = BitVec.ofNat 64 (call.text.bytes.size - 16) := by
    change reduced.reg 22#5 = _ at reducedCount
    rw [reducedCount, value, sixteen, length]
    have split : call.text.bytes.size = (call.text.bytes.size - 16) + 16 := by omega
    conv_lhs => rw [split]
    rw [BitVec.ofNat_add, BitVec.add_sub_cancel]
  have output : reduced.reg 21#5 = call.cpu.reg 14#5 :=
    (execute_keeps_register openTextCount measured _ (by decide)).trans
      ((execute_keeps_register openTagLength s _ (by decide)).trans ready.output)
  have stable : reduced.mem = s.mem := countMemory.trans unchanged
  have roomGrants : DataGrants (aeadCapacity 24#64 0xc6#64 2) reduced := by
    apply read_double_grants _ _ _ (open_gate_capacity_data reduced)
    · rw [output]
      exact call.outputAlign
    · rw [output]
      exact counted.read_grant _ _ (capacity_field_read call)
  obtain ⟨third, compared, capacityRun⟩ := counted.fragment active gates_checked.2.2.2.2.2.2.1 atCapacity image code roomGrants
  let room := execute (aeadCapacity 24#64 0xc6#64 2) reduced
  have roomArgs : GateArguments call room := reducedArgs.preserved (gate_registers reduced (by decide))
  obtain ⟨roomPC, codeOne, remaining, min, finalCount, roomMem⟩ := capacity_effect reduced 24#64 0xc6#64 2
  have available : outputCapacity reduced = BitVec.ofNat 64 call.capacity := by
    unfold outputCapacity at capacity ⊢
    rw [output, stable, ready.output] at *
    exact capacity
  have cap : (outputCapacity reduced).toNat = call.capacity := by
    rw [available, BitVec.toNat_ofNat, Nat.mod_eq_of_lt call.capacityFits]
  have comparedCount : (first ++ second ++ middle ++ third).length = 28 := by
    rw [List.length_append, List.length_append, firstCount, countRun.event_count, capacityRun.event_count]
    decide
  change room.pc = _ at roomPC
  rw [cap, atCapacity, BitVec.add_assoc] at roomPC
  change room.pc = routineAddress base .openPacket +
    (54#64 + (if call.capacity < 24 then 206#64 else 12#64)) at roomPC
  have lengthTrace := FragmentTrace.of_replay (inputs := []) countRun atCount (by simp)
  have capacityTrace : TerminalTrace (aeadCapacity 24#64 0xc6#64 2).dropLast
      (scalar (.branch .ltu 5#5 6#5 0xc6#64) 4) (routineAddress base .openPacket + 0x36#64)
      [(21#5, (aeadOutput call.cpu call.capacity).base)] third := by
    apply TerminalTrace.of_replay capacityRun atCapacity
    intro pair member
    obtain rfl := List.mem_singleton.mp member
    exact reducedArgs.output
  by_cases small : call.capacity < 24
  · have failure : call.capacity < 24 + (call.text.bytes.size - 16) := by omega
    refine ⟨room, _, compared, comparedCount.trans_le (by decide), ⟨?_, ?_, ?_, roomMem.trans (stable.trans ready.memory), roomArgs⟩, ?_⟩
    · simpa [openGateStatus, short, small, failure] using roomPC
    · intro answer failed
      simp only [openGateStatus, if_neg short, if_pos failure, Option.some.injEq] at failed
      subst answer
      exact codeOne
    · simp [openGateStatus, short, failure]
    · refine ⟨first, second, middle, third, [], by simp, enteredTrace, checked, ?_⟩
      simp only [if_neg short, if_pos small]
      exact ⟨lengthTrace, capacityTrace, True.intro⟩
  have atCompare : room.pc = routineAddress base .openPacket + 0x42#64 := by
    rw [if_neg small] at roomPC
    exact roomPC
  have noData : DataGrants (capacityAgainstCount 0xbe#64) room := by
    repeat' first | exact True.intro | exact rfl | constructor
  obtain ⟨tail, complete, comparison⟩ := compared.fragment active gates_checked.2.2.2.2.2.2.2 atCompare image code noData
  obtain ⟨lastPC, result, count, memFinal⟩ := capacity_against_count_effect room 0xbe#64
  have roomCount : (room.reg 22#5).toNat = call.text.bytes.size - 16 := by
    rw [show room.reg 22#5 = _ from finalCount, payload, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have avail : (room.reg 5#5 - room.reg 6#5).toNat = call.capacity - 24 := by
    rw [show room.reg 5#5 = _ from remaining, show room.reg 6#5 = _ from min, word_difference_of_fit, cap]
    · rfl
    · rw [cap]
      exact Nat.le_of_not_lt small
  have check : call.capacity - 24 < call.text.bytes.size - 16 ↔
      call.capacity < 24 + (call.text.bytes.size - 16) := by omega
  simp only [avail, roomCount, check] at lastPC
  refine ⟨_, _, complete, ?_, ⟨?_, ?_, fun _ => count.trans (finalCount.trans payload),
    memFinal.trans (roomMem.trans (stable.trans ready.memory)), roomArgs.preserved (gate_registers room (by decide))⟩, ?_⟩
  · rw [List.length_append, comparedCount, comparison.event_count]
    decide
  · rw [lastPC, atCompare]
    by_cases failure : call.capacity < 24 + (call.text.bytes.size - 16) <;>
      simp [openGateStatus, short, failure, BitVec.add_assoc]
  · intro answer failed
    by_cases failure : call.capacity < 24 + (call.text.bytes.size - 16)
    · simp only [openGateStatus, if_neg short, if_pos failure, Option.some.injEq] at failed
      subst answer
      exact result.trans codeOne
    · simp [openGateStatus, short, failure] at failed
  · refine ⟨first, second, middle, third, tail, rfl, enteredTrace, checked, ?_⟩
    simp only [if_neg short, if_neg small]
    exact ⟨lengthTrace, capacityTrace, TerminalTrace.of_replay comparison atCompare (by simp)⟩

end Crypto.Poly1305.RISCV64
