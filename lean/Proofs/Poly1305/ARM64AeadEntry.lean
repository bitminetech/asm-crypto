import Proofs.Poly1305.ARM64AeadResources

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (frameMem)
open Crypto.Keccak256.ARM64 (destinations scalar_preserves_gpr)

def aeadFinishOffset : AeadMode → Word
  | .seal => 276#64
  | .openPacket => 304#64

def aeadAcceptedOffset : AeadMode → Word
  | .seal => 80#64
  | .openPacket => 92#64

def gatesRead (mode : AeadMode) (textCount capacity : Nat) : Option Nat :=
  if mode = .openPacket ∧ textCount < 16 then some 6
  else if capacity < mode.minimumCapacity + (if mode = .seal then textCount else textCount - 16) then some 1
  else none

def sealGateEvents (pc sp text out : Word) (length capacity : Nat) : List InstructionObservation :=
  let fail := pc + 276#64
  let within := capacity < 40
  let count := if within then [] else
    [nextEvent (pc + 72#64) sp, branchEvent (pc + 76#64) sp
      (if capacity < 40 + length then fail else pc + 80#64)]
  stepEvents (pc + 52#64) sp [[], traceReads text [16#64], traceReads out [0#64], []] ++
    [branchEvent (pc + 68#64) sp (if within then fail else pc + 72#64)] ++ count

def openGateEvents (pc sp text out : Word) (length capacity : Nat) : List InstructionObservation :=
  let fail := pc + 304#64
  let short := length < 16
  let small := capacity < 24
  let count := if small then [] else
    [nextEvent (pc + 84#64) sp, branchEvent (pc + 88#64) sp
      (if capacity < 24 + (length - 16) then fail else pc + 92#64)]
  let room := if short then [] else
    stepEvents (pc + 68#64) sp [[], traceReads out [0#64], []] ++
      [branchEvent (pc + 80#64) sp (if small then fail else pc + 84#64)] ++ count
  stepEvents (pc + 52#64) sp [[], traceReads text [16#64], []] ++
    [branchEvent (pc + 64#64) sp (if short then fail else pc + 68#64)] ++ room

def aeadGateEvents {base mode} (call : AeadInvocation base mode) : List InstructionObservation :=
  aeadEntryEvents call.cpu.pc call.cpu.sp ++
    match mode with
    | .seal => sealGateEvents call.cpu.pc (aeadWorkspace call.cpu) (call.cpu.readReg64 .x2)
      (call.cpu.readReg64 .x4) call.text.bytes.size call.capacity
    | .openPacket => openGateEvents call.cpu.pc (aeadWorkspace call.cpu) (call.cpu.readReg64 .x2)
      (call.cpu.readReg64 .x4) call.text.bytes.size call.capacity

structure GateState (base : Word) (mode : AeadMode) (call : AeadInvocation base mode) (out : Arm64.State) : Prop where
  pc : out.pc = (aeadRoutine mode).address base +
    (if (gatesRead mode call.text.bytes.size call.capacity).isSome then aeadFinishOffset mode else aeadAcceptedOffset mode)
  status : ∀ status, gatesRead mode call.text.bytes.size call.capacity = some status →
    out.readReg64 .x0 = BitVec.ofNat 64 status
  count : gatesRead mode call.text.bytes.size call.capacity = none →
    (out.readReg64 .x24).toNat = mode.ciphertextSize call.text.bytes
  args : ∀ i : Fin 5, out.readReg64 (.gpr (BitVec.ofNat 5 (19 + i.val))) =
    call.cpu.readReg64 (.gpr (BitVec.ofNat 5 i.val))
  sp : out.sp = aeadWorkspace call.cpu
  memory : out.mem = frameMem call.cpu 96#64
  live : out.status = .Running

theorem AeadReplay.fragment {base : Word} {r : LinkedRoutine} {s current : Arm64.State}
    {ops : List Arm64.Instr} {obs : List InstructionObservation} {off : Nat}
    (prior : AeadReplay base s obs current) (check : checkStraightLine (routineImage r.bytes) off ops = true)
    (pc : current.pc = r.address base + BitVec.ofNat 64 off)
    (loaded : (r.program base).CodeLoaded s.mem) (running : (runDecoded ops current).status = .Running) :
    ∃ events, AeadReplay base s (obs ++ events) (runDecoded ops current) ∧
      Replay (r.program base) current ops events (runDecoded ops current) := by
  obtain ⟨events, proof⟩ := fragment_replay check pc (prior.keeps_code _ loaded) running
  exact ⟨events, prior.append (.poly (proof.linked (checkStraightLine_permitted check))), proof⟩

private theorem AeadStart.arguments {base : Word} {mode : AeadMode} {s t : Arm64.State}
    (a : AeadStart base mode s t) (i : Fin 5) :
    t.readReg64 (.gpr (BitVec.ofNat 5 (19 + i.val))) = s.readReg64 (.gpr (BitVec.ofNat 5 i.val)) := by
  obtain ⟨i, hi⟩ := i
  interval_cases i
  · exact a.key
  · exact a.nonce
  · exact a.text
  · exact a.aad
  · exact a.output

theorem preserves_arguments (ops : List Arm64.Instr) (s : Arm64.State) (i : Fin n)
    (ordinary : ops.all permittedInstruction = true)
    (dest : ∀ op ∈ ops, (.gpr (BitVec.ofNat 5 (19 + i.val)) : Arm64.Reg) ∉ destinations op) :
    (runDecoded ops s).readReg64 (.gpr (BitVec.ofNat 5 (19 + i.val))) =
      s.readReg64 (.gpr (BitVec.ofNat 5 (19 + i.val))) := by
  induction ops generalizing s with
  | nil => rfl
  | cons head tail ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ordinary
    change (runDecoded tail (Crypto.ChaCha20.ARM64.execute head s)).readReg64 _ = _
    rw [ih _ ordinary.2 (fun op h => dest op (List.mem_cons_of_mem _ h))]
    exact scalar_preserves_gpr _ _ _ ordinary.1 (dest _ List.mem_cons_self)

private theorem gate_arguments (ops : List Arm64.Instr) (s : Arm64.State) (i : Fin 5)
    (member : ops = sealCapacity ∨ ops = openTagLength ∨ ops = openCapacity) :
    (runDecoded ops s).readReg64 (.gpr (BitVec.ofNat 5 (19 + i.val))) =
      s.readReg64 (.gpr (BitVec.ofNat 5 (19 + i.val))) := by
  have check : ∀ j : Fin 5, (sealCapacity ++ openTagLength ++ openCapacity).all
      (fun ins => (destinations ins).all fun r => decide (r ≠ .gpr (BitVec.ofNat 5 (19 + j.val)))) = true := by decide +kernel
  rcases member with rfl | rfl | rfl
  all_goals
    apply preserves_arguments
    · decide +kernel
    · intro op present
      have allSites : op ∈ sealCapacity ++ openTagLength ++ openCapacity := by simp only [List.mem_append]; tauto
      intro found
      have forbidden := List.all_eq_true.mp (List.all_eq_true.mp (check i) op allSites) _ found
      exact of_decide_eq_true forbidden rfl

private theorem seal_capacity_checked : checkStraightLine sealImage 52 sealCapacity = true := by decide +kernel
private theorem seal_count_checked : checkStraightLine sealImage 72 sealCount = true := by decide +kernel
private theorem open_tag_checked : checkStraightLine openImage 52 openTagLength = true := by decide +kernel
private theorem open_capacity_checked : checkStraightLine openImage 68 openCapacity = true := by decide +kernel
private theorem open_count_checked : checkStraightLine openImage 84 openCount = true := by decide +kernel

private theorem start_count {base : Word} {mode : AeadMode} (call : AeadInvocation base mode)
    {s : Arm64.State} (state : AeadStart base mode call.cpu s) :
    sealTextCount s = BitVec.ofNat 64 call.text.bytes.size := by
  rw [sealTextCount, state.text, state.memory]
  exact call.frame_text_encoding.count

private theorem start_capacity {base : Word} {mode : AeadMode} (call : AeadInvocation base mode)
    {s : Arm64.State} (state : AeadStart base mode call.cpu s) :
    outputCapacity s = BitVec.ofNat 64 call.capacity := by
  rw [outputCapacity, state.output, state.memory]
  exact call.frame_capacity

private theorem count_value {n : Nat} (fit : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7000000 in
theorem seal_gate {base : Word} (call : AeadInvocation base .seal) :
    ∃ out events, AeadReplay base call.cpu events out ∧ events.length ≤ 20 ∧ GateState base .seal call out ∧ events = aeadGateEvents call := by
  obtain ⟨s, first, front, beginCost, inputs, entryTrace⟩ := aead_start call
  have needCount : s.mem.canRead (s.readReg64 .x21 + 16#64) 8 = true := by
    rw [inputs.text]
    exact front.keeps_read _ _ (call.text_canRead 16 8 (by decide))
  have needCap : s.mem.canRead (s.readReg64 .x23) 8 = true := by
    rw [inputs.output]
    exact front.keeps_read _ _ call.capacity_canRead
  have capValue := start_capacity call inputs
  have lengthValue := start_count call inputs
  let checked := runDecoded sealCapacity s
  obtain ⟨pc, code, cap, len, mem, sp, live⟩ := seal_capacity_effect s needCount needCap
  have live' := live.trans inputs.running
  have static := call.code .seal (by simp [aeadRoutines, aeadRoutine])
  obtain ⟨second, capRun, capReplay⟩ := front.fragment (r := .seal) seal_capacity_checked inputs.pc static live'
  have capLength : (first ++ second).length = 18 := by
    rw [List.length_append, beginCost, capReplay.event_count]
    decide
  have args (i : Fin 5) : checked.readReg64 (.gpr (BitVec.ofNat 5 (19 + i.val))) =
      call.cpu.readReg64 (.gpr (BitVec.ofNat 5 i.val)) :=
    (gate_arguments sealCapacity s i (Or.inl rfl)).trans (inputs.arguments i)
  rw [capValue, count_value call.capacityFits] at pc
  rw [lengthValue] at len
  have atEntry : s.pc = call.cpu.pc + 52#64 := by rw [inputs.pc, call.pc]
  have capTrace := capReplay.decoded_events
  rw [seal_capacity_events s needCount needCap, inputs.text, inputs.output, inputs.sp, pc, atEntry] at capTrace
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at capTrace
  by_cases firstFailure : call.capacity < 40
  · have result : gatesRead .seal call.text.bytes.size call.capacity = some 1 := by
      simp only [gatesRead, AeadMode.minimumCapacity, reduceCtorEq, false_and, if_false, if_true]
      rw [if_pos (by omega : call.capacity < 40 + call.text.bytes.size)]
    have dest : checked.pc = (aeadRoutine .seal).address base + aeadFinishOffset .seal := by
      rw [pc, if_pos firstFailure, inputs.pc, BitVec.add_assoc]
      rfl
    exact ⟨checked, _, capRun, by omega,
      ⟨by simpa [result] using dest, fun status eq => by rw [result] at eq; cases eq; exact code,
        fun h => by simp [result] at h, args, sp.trans inputs.sp, mem.trans inputs.memory, live'⟩, by
        rw [entryTrace, capTrace]
        simp [aeadGateEvents, sealGateEvents, firstFailure, List.append_assoc]⟩
  have here : checked.pc = LinkedRoutine.seal.address base + 72#64 := by
    rw [pc, if_neg firstFailure, inputs.pc, BitVec.add_assoc]
    rfl
  let out := runDecoded sealCount checked
  obtain ⟨next, memory, stack, active, kept⟩ := count_effect checked 200#64
  have countNat : (checked.readReg64 .x24).toNat = call.text.bytes.size := by rw [len, count_value call.text_count_fits]
  have capNat : (checked.readReg64 .x9).toNat = call.capacity - 40 := by
    rw [cap, capValue, word_difference_of_fit]
    · rw [count_value call.capacityFits]; rfl
    · rw [count_value call.capacityFits]; exact Nat.le_of_not_lt firstFailure
  have room : call.capacity - 40 < call.text.bytes.size ↔ call.capacity < 40 + call.text.bytes.size := by omega
  simp only [capNat, countNat, room] at next
  obtain ⟨third, replay, countReplay⟩ := capRun.fragment (r := .seal) seal_count_checked here static (active.trans live')
  have total : (first ++ second ++ third).length ≤ 20 := by
    rw [List.length_append, capLength, countReplay.event_count]
    decide
  refine ⟨out, _, replay, total, ⟨?_, ?_, ?_, fun i => (kept _).trans (args i), stack.trans (sp.trans inputs.sp),
    memory.trans (mem.trans inputs.memory), active.trans live'⟩, ?_⟩
  · have after : out.pc = _ := next
    rw [after, here]
    by_cases small : call.capacity < 40 + call.text.bytes.size <;>
      simp [gatesRead, AeadMode.minimumCapacity, small, aeadRoutine, aeadFinishOffset, aeadAcceptedOffset, BitVec.add_assoc]
  · intro status h
    by_cases small : call.capacity < 40 + call.text.bytes.size
    · simp [gatesRead, AeadMode.minimumCapacity, small] at h
      subst status
      exact (kept .x0).trans code
    · simp [gatesRead, AeadMode.minimumCapacity, small] at h
  · intro _
    exact (congrArg BitVec.toNat (kept .x24)).trans countNat
  · have observed := countReplay.decoded_events
    rw [show Crypto.HMACSHA256.ARM64.decodedEvents sealCount checked = _
      from compare_events checked 200#64] at observed
    change third = [nextEvent checked.pc checked.sp,
      branchEvent (checked.pc + 4#64) checked.sp (runDecoded sealCount checked).pc] at observed
    rw [show (runDecoded sealCount checked).pc = _ from next, sp, inputs.sp, here,
      ← (show call.cpu.pc = LinkedRoutine.seal.address base from call.pc)] at observed
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at observed
    rw [entryTrace, capTrace, observed]
    by_cases small : call.capacity < 40 + call.text.bytes.size <;>
      simp [aeadGateEvents, sealGateEvents, firstFailure, small, List.append_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10500000 in
theorem open_gate {base : Word} (call : AeadInvocation base .openPacket) :
    ∃ out events, AeadReplay base call.cpu events out ∧ events.length ≤ 23 ∧ GateState base .openPacket call out ∧ events = aeadGateEvents call := by
  obtain ⟨s, first, front, beginCost, input, entryTrace⟩ := aead_start call
  have needCount : s.mem.canRead (s.readReg64 .x21 + 16#64) 8 = true := by
    rw [input.text]
    exact front.keeps_read _ _ (call.text_canRead 16 8 (by decide))
  have header := start_count call input
  let measured := runDecoded openTagLength s
  obtain ⟨pc, statusCode, resultCount, mem, sp, live⟩ := open_tag_length_effect s needCount
  have live' := live.trans input.running
  have static := call.code .openPacket (by simp [aeadRoutines, aeadRoutine])
  obtain ⟨second, tagRun, tagReplay⟩ := front.fragment (r := .openPacket) open_tag_checked input.pc static live'
  have tagLength : (first ++ second).length = 17 := by
    rw [List.length_append, beginCost, tagReplay.event_count]
    decide
  have args (i : Fin 5) : measured.readReg64 (.gpr (BitVec.ofNat 5 (19 + i.val))) =
      call.cpu.readReg64 (.gpr (BitVec.ofNat 5 i.val)) :=
    (gate_arguments openTagLength s i (Or.inr (Or.inl rfl))).trans (input.arguments i)
  rw [header, count_value call.text_count_fits] at pc
  rw [header] at resultCount
  have inputPC : s.pc = call.cpu.pc + 52#64 := by rw [input.pc, call.pc]
  have tagTrace := tagReplay.decoded_events
  rw [open_tag_length_events s needCount, input.text, input.sp, pc, inputPC] at tagTrace
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at tagTrace
  by_cases short : call.text.bytes.size < 16
  · have result : gatesRead .openPacket call.text.bytes.size call.capacity = some 6 := by simp [gatesRead, short]
    have dest : measured.pc = LinkedRoutine.openPacket.address base + 304#64 := by
      rw [pc, if_pos short, input.pc, BitVec.add_assoc]
      rfl
    exact ⟨measured, _, tagRun, by omega,
      ⟨by simpa [result] using dest, fun status eq => by rw [result] at eq; cases eq; exact statusCode,
        fun h => by simp [result] at h, args, sp.trans input.sp, mem.trans input.memory, live'⟩, by
        rw [entryTrace, tagTrace]
        simp [aeadGateEvents, openGateEvents, short, List.append_assoc]⟩
  have goodLength : 16 ≤ call.text.bytes.size := Nat.le_of_not_lt short
  have here : measured.pc = LinkedRoutine.openPacket.address base + 68#64 := by
    rw [pc, if_neg short, input.pc, BitVec.add_assoc]
    rfl
  have outPtr : measured.readReg64 .x23 = call.cpu.readReg64 .x4 := args ⟨4, by decide⟩
  have needCap : measured.mem.canRead (measured.readReg64 .x23) 8 = true := by
    rw [outPtr]
    exact tagRun.keeps_read _ _ call.capacity_canRead
  have capValue : outputCapacity measured = BitVec.ofNat 64 call.capacity := by
    rw [outputCapacity, outPtr, mem, input.memory]
    exact call.frame_capacity
  let checked := runDecoded openCapacity measured
  obtain ⟨branch, code, capacity, length, memory, stack, awake⟩ := open_capacity_effect measured needCap
  rw [capValue, count_value call.capacityFits] at branch
  have capLength : (checked.readReg64 .x24).toNat = call.text.bytes.size - 16 := by
    rw [length, resultCount, word_difference_of_fit]
    · rw [count_value call.text_count_fits]; rfl
    · rw [count_value call.text_count_fits]; exact goodLength
  have args' (i : Fin 5) : checked.readReg64 (.gpr (BitVec.ofNat 5 (19 + i.val))) =
      call.cpu.readReg64 (.gpr (BitVec.ofNat 5 i.val)) :=
    (gate_arguments openCapacity measured i (Or.inr (Or.inr rfl))).trans (args i)
  have alive := awake.trans live'
  obtain ⟨third, checkedRun, checkedReplay⟩ := tagRun.fragment (r := .openPacket) open_capacity_checked here static alive
  have checkLength : (first ++ second ++ third).length = 21 := by
    rw [List.length_append, tagLength, checkedReplay.event_count]
    decide
  have capTrace := checkedReplay.decoded_events
  rw [open_capacity_events measured needCap, outPtr, sp, input.sp, branch, here, ← (show call.cpu.pc = LinkedRoutine.openPacket.address base from call.pc)] at capTrace
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at capTrace
  by_cases tooSmall : call.capacity < 24
  · have insuff : call.capacity < 24 + (call.text.bytes.size - 16) := by omega
    have result : gatesRead .openPacket call.text.bytes.size call.capacity = some 1 := by
      simp [gatesRead, AeadMode.minimumCapacity, short, insuff]
    have dest : checked.pc = LinkedRoutine.openPacket.address base + 304#64 := by
      rw [branch, if_pos tooSmall, here, BitVec.add_assoc]
      rfl
    exact ⟨checked, _, checkedRun, by omega,
      ⟨by simpa [result] using dest, fun status eq => by rw [result] at eq; cases eq; exact code,
        fun h => by simp [result] at h, args', stack.trans (sp.trans input.sp),
        memory.trans (mem.trans input.memory), alive⟩, by
        rw [entryTrace, tagTrace, capTrace]
        simp [aeadGateEvents, openGateEvents, short, tooSmall, List.append_assoc]⟩
  have comparePC : checked.pc = LinkedRoutine.openPacket.address base + 84#64 := by
    rw [branch, if_neg tooSmall, here, BitVec.add_assoc]
    rfl
  have capSafe : (checked.readReg64 .x9).toNat = call.capacity - 24 := by
    rw [capacity, capValue, word_difference_of_fit]
    · rw [count_value call.capacityFits]; rfl
    · rw [count_value call.capacityFits]; exact Nat.le_of_not_lt tooSmall
  let out := runDecoded openCount checked
  obtain ⟨next, sameMem, sameSP, endLive, kept⟩ := count_effect checked 216#64
  have need : call.capacity - 24 < call.text.bytes.size - 16 ↔ call.capacity < 24 + (call.text.bytes.size - 16) := by omega
  simp only [capSafe, capLength, need] at next
  obtain ⟨last, replay, ended⟩ := checkedRun.fragment (r := .openPacket) open_count_checked comparePC static (endLive.trans alive)
  have total : (first ++ second ++ third ++ last).length ≤ 23 := by
    rw [List.length_append, checkLength, ended.event_count]
    decide
  refine ⟨out, _, replay, total, ⟨?_, ?_, ?_, fun i => (kept _).trans (args' i),
    sameSP.trans (stack.trans (sp.trans input.sp)), sameMem.trans (memory.trans (mem.trans input.memory)),
    endLive.trans alive⟩, ?_⟩
  · have after : out.pc = _ := next
    rw [after, comparePC]
    by_cases small : call.capacity < 24 + (call.text.bytes.size - 16) <;>
      simp [gatesRead, AeadMode.minimumCapacity, short, small, aeadRoutine, aeadFinishOffset, aeadAcceptedOffset,
        BitVec.add_assoc]
  · intro status h
    by_cases small : call.capacity < 24 + (call.text.bytes.size - 16)
    · simp [gatesRead, AeadMode.minimumCapacity, short, small] at h
      subst status
      exact (kept .x0).trans code
    · simp [gatesRead, AeadMode.minimumCapacity, short, small] at h
  · intro _
    exact (congrArg BitVec.toNat (kept .x24)).trans capLength
  · have observed := ended.decoded_events
    rw [show Crypto.HMACSHA256.ARM64.decodedEvents openCount checked = _
      from compare_events checked 216#64] at observed
    change last = [nextEvent checked.pc checked.sp,
      branchEvent (checked.pc + 4#64) checked.sp (runDecoded openCount checked).pc] at observed
    rw [show (runDecoded openCount checked).pc = _ from next, stack, sp, input.sp, comparePC,
      ← (show call.cpu.pc = LinkedRoutine.openPacket.address base from call.pc)] at observed
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at observed
    rw [entryTrace, tagTrace, capTrace, observed]
    by_cases small : call.capacity < 24 + (call.text.bytes.size - 16) <;>
      simp [aeadGateEvents, openGateEvents, short, tooSmall, small, List.append_assoc]

theorem aead_gates {base : Word} {mode : AeadMode} (call : AeadInvocation base mode) :
    ∃ out events, AeadReplay base call.cpu events out ∧ events.length ≤ 23 ∧ GateState base mode call out ∧ events = aeadGateEvents call := by
  cases mode
  · obtain ⟨out, events, run, cost, result, model⟩ := seal_gate call
    exact ⟨out, events, run, cost.trans (by decide), result, model⟩
  · exact open_gate call

end Crypto.Poly1305.ARM64
