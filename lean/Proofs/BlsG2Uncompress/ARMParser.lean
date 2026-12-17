import Proofs.BlsG2Uncompress.ARMParserAdmission
import Proofs.BlsFpFromBytes.ARMStandardSchedule
import Proofs.BlsFpFromBytes.ARMStandardTrace

namespace Crypto.BlsG2Uncompress.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation ModeledCPUABI instructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp12Mul.ARM64 (restore_linked_path view_mem view_reg)
open Crypto.BlsG2Compress.ARM64 (field_words_view)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsFpNeg.ARM64 (readWords)

local notation "Parser" => Crypto.BlsFpFromBytes.StandardARM64.Invocation
local notation "parserContract" => Crypto.BlsFpFromBytes.StandardARM64.Result
local notation "parseScope" => Crypto.BlsFpFromBytes.StandardARM64.scope
local notation "parseOutput" => Crypto.BlsFpFromBytes.StandardARM64.outputRegion
local notation "parseStack" => Crypto.BlsFpFromBytes.StandardARM64.stackRegion
local notation "decoded" => Crypto.BlsFpFromBytes.reference
local notation "ParserPublic" => Crypto.BlsFpFromBytes.StandardARM64.SamePublic

open Crypto.BlsFpFromBytes.StandardARM64 (AcceptPath RejectPath stepBound prepared call finished
  accept_path reject_path call_ready return_frame serial_accept serial_reject public_accept public_reject public_valid)

private theorem accepted_parser_path {base : Address} (c : Parser base) (valid : c.valid) :
    ∃ a b d e, AcceptPath c a b d e ∧ parserContract c (finished c.cpu) ∧
      (a ++ b ++ [instructionObservation call (prepared c.cpu)] ++ d ++ e).length ≤ stepBound := by
  have ready := call_ready c valid
  obtain ⟨output, memory, value, pc, stack, live⟩ := ready.multiply valid
  have frame := return_frame ready output memory stack
  obtain ⟨a, b, d, e, path⟩ := accept_path c valid ready pc live frame
  refine ⟨a, b, d, e, path, serial_accept valid ready output memory value live frame, ?_⟩
  simp only [List.length_append, List.length_singleton, path.entry.event_count, path.prepare.event_count,
    path.multiply.event_count, path.tail.event_count]
  decide +kernel

private theorem rejected_parser_path {base : Address} (c : Parser base) (invalid : ¬ c.valid) :
    ∃ a b, RejectPath c a b ∧ (a ++ b).length ≤ stepBound := by
  obtain ⟨a, b, path⟩ := reject_path c invalid
  refine ⟨a, b, path, ?_⟩
  simp only [List.length_append, path.entryEvents.event_count, path.tail.event_count]
  decide +kernel

private theorem parser_serial {base : Address} (p : Parser base) :
    ∃ state events, LinkedExecution (Crypto.BlsFpFromBytes.StandardARM64.imageAt base) p.cpu events state ∧
      parserContract p state := by
  by_cases valid : p.valid
  · obtain ⟨_, _, _, _, path, result, _⟩ := accepted_parser_path p valid
    exact ⟨_, _, path.linked, result⟩
  · obtain ⟨_, _, path⟩ := reject_path p valid
    exact ⟨_, _, path.linked, serial_reject p valid⟩

private theorem parser_serial_pair {base : Address} {a b : Parser base} (same : ParserPublic a b) :
    ∃ outA outB events, events.length ≤ stepBound ∧
      LinkedExecution (Crypto.BlsFpFromBytes.StandardARM64.imageAt base) a.cpu events outA ∧
      LinkedExecution (Crypto.BlsFpFromBytes.StandardARM64.imageAt base) b.cpu events outB ∧
      parserContract a outA ∧ parserContract b outB := by
  by_cases validA : a.valid
  · have validB := (public_valid same).mp validA
    obtain ⟨_, _, _, _, left, valueA, bound⟩ := accepted_parser_path a validA
    obtain ⟨_, _, _, _, right, valueB, _⟩ := accepted_parser_path b validB
    have trace := public_accept same validA validB left right
    exact ⟨_, _, _, bound, left.linked, trace.symm ▸ right.linked, valueA, valueB⟩
  · have validB : ¬ b.valid := fun h => validA ((public_valid same).mpr h)
    obtain ⟨_, _, left, bound⟩ := rejected_parser_path a validA
    obtain ⟨_, _, right, _⟩ := rejected_parser_path b validB
    have trace := public_reject same validA validB left right
    exact ⟨_, _, _, bound, left.linked, trace.symm ▸ right.linked, serial_reject a validA, serial_reject b validB⟩

private def entryBytes (entry : State) : FieldElement :=
  (readWords entry.mem (Crypto.BlsFpFromBytes.StandardARM64.inputRegion entry).base).bytes

structure ParserPhysical (base : Address) (entry out : State) : Prop where
  status : out.readReg64 .x0 = Crypto.BlsFpFromBytes.status (entryBytes entry)
  output : ∀ field, decoded (entryBytes entry) = some field →
    (readWords out.mem (parseOutput entry).base).bytes = field
  returns : out.pc = entry.readReg64 .lr
  live : out.status = .Running
  stack : out.sp = entry.sp
  saved : ∀ reg : Fin 31, 18 ≤ reg.val →
    out.readReg64 (.gpr (BitVec.ofNat 5 reg.val)) = entry.readReg64 (.gpr (BitVec.ofNat 5 reg.val))
  frame : ∀ a, ¬(parseScope (fromBytesAt base) entry).exclusive a →
    out.mem.cells a = entry.mem.cells a

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4400000 in
theorem parser_lift {base : Address} (entry : State) (p : Parser (fromBytesAt base))
    (cpu : p.cpu = parserView base entry) {small : State} {trace : List InstructionObservation}
    (serial : LinkedExecution (Crypto.BlsFpFromBytes.StandardARM64.imageAt (fromBytesAt base)) p.cpu trace small)
    (result : parserContract p small) :
    ∃ out, LinkedExecution (Crypto.BlsFpFromBytes.StandardARM64.imageAt (fromBytesAt base)) entry trace out ∧
      ParserPhysical base entry out := by
  have bytes : p.bytes = entryBytes entry := by
    change (readWords p.cpu.mem (Crypto.BlsFpFromBytes.StandardARM64.inputRegion p.cpu).base).bytes = _
    rw [cpu]
    change (readWords _ (Crypto.BlsFpFromBytes.StandardARM64.inputRegion entry).base).bytes = _
    rw [parserView, view_mem, field_words_view]
    rfl
  rw [cpu] at serial
  obtain ⟨out, actual, seen, unchanged⟩ := restore_linked_path serial entry rfl
  obtain ⟨status, value, returns, live, abi, _⟩ := result
  have reado (r : Arm64.Reg) : small.readReg64 r = out.readReg64 r := by rw [seen, view_reg]
  have readi (r : Arm64.Reg) : p.cpu.readReg64 r = entry.readReg64 r := by rw [cpu, parserView, view_reg]
  refine ⟨out, actual, ⟨?_, ?_, ?_, ?_, ?_, ?_, unchanged⟩⟩
  · rw [← reado, status, bytes]
  · intro field accepted
    have fact := value.1 field (bytes.symm ▸ accepted)
    rw [seen, cpu] at fact
    change (readWords _ (parseOutput entry).base).bytes = field at fact
    rwa [view_mem, field_words_view] at fact
  · exact (congrArg State.pc seen).symm.trans (returns.trans (readi _))
  · exact (congrArg State.status seen).symm.trans live
  · have stackInView : p.cpu.sp = (parserView base entry).sp := congrArg State.sp cpu
    exact (congrArg State.sp seen).symm.trans (abi.stack.trans stackInView)
  · intro reg held
    exact (reado _).symm.trans ((abi.x18_to_x30 reg held).trans (readi _))

theorem parser_physical {base : Address} (entry : State) (p : Parser (fromBytesAt base))
    (cpu : p.cpu = parserView base entry) :
    ∃ out events, LinkedExecution (Crypto.BlsFpFromBytes.StandardARM64.imageAt (fromBytesAt base)) entry events out ∧
      ParserPhysical base entry out := by
  obtain ⟨_, _, native, result⟩ := parser_serial p
  obtain ⟨out, path, lifted⟩ := parser_lift entry p cpu native result
  exact ⟨out, _, path, lifted⟩

theorem parser_physical_pair {base : Address} (a b : State) (p q : Parser (fromBytesAt base))
    (pCPU : p.cpu = parserView base a) (qCPU : q.cpu = parserView base b) (same : ParserPublic p q) :
    ∃ outA outB trace, trace.length ≤ stepBound ∧
      LinkedExecution (Crypto.BlsFpFromBytes.StandardARM64.imageAt (fromBytesAt base)) a trace outA ∧
      LinkedExecution (Crypto.BlsFpFromBytes.StandardARM64.imageAt (fromBytesAt base)) b trace outB ∧
      ParserPhysical base a outA ∧ ParserPhysical base b outB := by
  obtain ⟨_, _, trace, bound, checkedA, checkedB, resultA, resultB⟩ := parser_serial_pair same
  obtain ⟨outA, nativeA, valueA⟩ := parser_lift a p pCPU checkedA resultA
  obtain ⟨outB, nativeB, valueB⟩ := parser_lift b q qCPU checkedB resultB
  exact ⟨outA, outB, trace, bound, nativeA, nativeB, valueA, valueB⟩

def parserInput (high : Bool) (origin s : State) : FieldElement := (readWords s.mem (parseSource high origin).base).bytes

structure ParserOutcome (high : Bool) (base : Address) (origin before out : State) : Prop where
  cursor : Cursor base origin out ((parseSite high).offset + 4)
  status : out.readReg64 .x0 = Crypto.BlsFpFromBytes.status (parserInput high origin before)
  value : ∀ field, decoded (parserInput high origin before) = some field →
    (readWords out.mem (parseResult high origin).base).bytes = field
  frame : ∀ p, ¬(parserFrame origin).Contains p → ¬(parseResult high origin).Contains p →
    out.mem.cells p = before.mem.cells p

private theorem parser_entry_context (high : Bool) {base : Address} (c : Invocation base) {s : State}
    (cur : Cursor base c.cpu s (parseSite high).start) (ctx : Context base c.cpu s) :
    Context base c.cpu (entered (parseSite high) s) := by
  have dispatch := entered_effect (parseSite high) base s cur.pc
  exact ctx.advance (invoke_segment (parseSite high) cur.pc (ctx.loaded .wrapper) cur.live)
    (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) dispatch.memory)
    (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) dispatch.memory)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4400000 in
private theorem parser_outcome (high : Bool) {base : Address} (c : Invocation base) {s out : State}
    (cur : Cursor base c.cpu s (parseSite high).start) (result : ParserPhysical base (entered (parseSite high) s) out) :
    ParserOutcome high base c.cpu s out := by
  let entry := entered (parseSite high) s
  have dispatch := entered_effect (parseSite high) base s cur.pc
  have geo := parser_geometry high cur.pc cur.stack
  have sameBytes : entryBytes entry = parserInput high c.cpu s := by
    unfold entryBytes parserInput
    rw [geo.source, dispatch.memory]
  have heldCursor : Cursor base c.cpu out ((parseSite high).offset + 4) :=
    ⟨result.returns.trans dispatch.link, result.stack.trans (dispatch.stack.trans cur.stack),
      (result.saved 19 (by decide)).trans (dispatch.input.trans cur.inputPointer),
      (result.saved 20 (by decide)).trans (dispatch.output.trans cur.outputPointer),
      (result.saved 21 (by decide)).trans (dispatch.header.trans cur.header), result.live⟩
  refine ⟨heldCursor, ?_, ?_, ?_⟩
  · exact result.status.trans (congrArg Crypto.BlsFpFromBytes.status sameBytes)
  · intro field accepted
    have fact := result.output field (sameBytes.symm ▸ accepted)
    rwa [geo.destination] at fact
  · intro a awayFrame awayResult
    have outside : ¬(parseScope (fromBytesAt base) entry).exclusive a := by
      change ¬((parseStack entry).Contains a ∨ (parseOutput entry).Contains a)
      rw [geo.stack, geo.destination]
      exact fun h => h.elim awayFrame awayResult
    exact (result.frame a outside).trans (congrArg (fun m : Arm64.Memory => m.cells a) dispatch.memory)

theorem parse_effect (high : Bool) {base : Address} (c : Invocation base) {s : State}
    (cur : Cursor base c.cpu s (parseSite high).start) (ctx : Context base c.cpu s) :
    ∃ out events, LinkedExecution (imageAt base) s events out ∧ ParserOutcome high base c.cpu s out := by
  have linked := invoke_segment (parseSite high) cur.pc (ctx.loaded .wrapper) cur.live
  let child := parserInvocation high c cur (parser_entry_context high c cur ctx)
  obtain ⟨out, _, actual, result⟩ := parser_physical (entered (parseSite high) s) child rfl
  exact ⟨out, _, linked.append (embed_parse actual), parser_outcome high c cur result⟩

private theorem parser_view_bytes (high : Bool) {base : Address} (c : Invocation base) {s : State}
    (cur : Cursor base c.cpu s (parseSite high).start) (ctx : Context base c.cpu s) :
    (parserInvocation high c cur (parser_entry_context high c cur ctx)).bytes = parserInput high c.cpu s := by
  change (readWords (parserView base (entered (parseSite high) s)).mem
    (Crypto.BlsFpFromBytes.StandardARM64.inputRegion (entered (parseSite high) s)).base).bytes = _
  have geo := parser_geometry high cur.pc cur.stack
  have dispatch := entered_effect (parseSite high) base s cur.pc
  rw [parserView, view_mem, field_words_view, geo.source, dispatch.memory]
  rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4800000 in
theorem paired_parse_effect (high : Bool) {base : Address} (a b : Invocation base) {s t : State}
    (left : Cursor base a.cpu s (parseSite high).start) (right : Cursor base b.cpu t (parseSite high).start)
    (ctxA : Context base a.cpu s) (ctxB : Context base b.cpu t)
    (stack : a.cpu.sp = b.cpu.sp) (bytes : parserInput high a.cpu s = parserInput high b.cpu t) :
    ∃ outA outB trace, trace.length ≤ 3 + stepBound ∧
      LinkedExecution (imageAt base) s trace outA ∧ LinkedExecution (imageAt base) t trace outB ∧
      ParserOutcome high base a.cpu s outA ∧ ParserOutcome high base b.cpu t outB := by
  let p := parserInvocation high a left (parser_entry_context high a left ctxA)
  let q := parserInvocation high b right (parser_entry_context high b right ctxB)
  have ga := parser_geometry high left.pc left.stack
  have gb := parser_geometry high right.pc right.stack
  have ep := entered_effect (parseSite high) base s left.pc
  have eq := entered_effect (parseSite high) base t right.pc
  have work : workingStack a.cpu = workingStack b.cpu := congrArg (· - 496#64) stack
  have inputs : p.bytes = q.bytes :=
    (parser_view_bytes high a left ctxA).trans (bytes.trans (parser_view_bytes high b right ctxB).symm)
  have same : ParserPublic p q := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change (entered (parseSite high) s).sp = (entered (parseSite high) t).sp
      rw [ep.stack, eq.stack, left.stack, right.stack, work]
    · change (Crypto.BlsFpFromBytes.StandardARM64.inputRegion (entered (parseSite high) s)).base =
        (Crypto.BlsFpFromBytes.StandardARM64.inputRegion (entered (parseSite high) t)).base
      rw [ga.source, gb.source, parse_source_base, parse_source_base, work]
    · change (parseOutput (entered (parseSite high) s)).base = (parseOutput (entered (parseSite high) t)).base
      rw [ga.destination, gb.destination, parse_result_base, parse_result_base, work]
    · change (entered (parseSite high) s).readReg64 .lr = (entered (parseSite high) t).readReg64 .lr
      rw [ep.link, eq.link]
    · unfold Crypto.BlsFpFromBytes.StandardARM64.Invocation.valid
      rw [inputs]
  obtain ⟨outA, outB, trace, bound, childA, childB, resultA, resultB⟩ :=
    parser_physical_pair (entered (parseSite high) s) (entered (parseSite high) t) p q rfl rfl same
  have invokeA := invoke_segment (parseSite high) left.pc (ctxA.loaded .wrapper) left.live
  have invokeB := invoke_segment (parseSite high) right.pc (ctxB.loaded .wrapper) right.live
  rw [invoke_observations (parseSite high) base s left.pc, left.stack] at invokeA
  rw [invoke_observations (parseSite high) base t right.pc, right.stack, ← work] at invokeB
  refine ⟨outA, outB, _, ?_, invokeA.append (embed_parse childA), invokeB.append (embed_parse childB),
    parser_outcome high a left resultA, parser_outcome high b right resultB⟩
  rw [List.length_append, invoke_events_length]
  cases high <;> exact Nat.add_le_add_left bound 3

#print axioms parser_lift
#print axioms parser_physical
#print axioms parser_physical_pair
#print axioms parse_effect
#print axioms paired_parse_effect

end Crypto.BlsG2Uncompress.ARM64
