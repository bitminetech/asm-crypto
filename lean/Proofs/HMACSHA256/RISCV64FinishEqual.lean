import Proofs.HMACSHA256.RISCV64FinishSailPlacement
import Proofs.StatelessBaseline

namespace Crypto.HMACSHA256.RISCV64.hmac_finish

open Crypto.RISCV64 Crypto.RISCV64.SailPort Crypto.Reference Crypto.Baseline
open Crypto.ARM64.Imported (memoryBytes32)

def finishFrame (s : CPU) : Region := ⟨s.reg 2#5 - 720#64, 720⟩
def finishStepBound (count : Nat) : Nat := 75 + callSteps count + callSteps 96

structure FinishSailEnvironment (scope : BorrowScope) where
  schedule : MemorySchedule scope.protected
  effect : Nat → CPU → AccessEvent
  allowed : ∀ tick state, EnvironmentAccess scope (effect tick state)

structure FinishSailResult (s out : CPU) (input : ByteList) (key : HmacKeyBlock) (scope : BorrowScope) : Prop where
  returnPC : out.pc = s.reg 1#5
  stack : out.reg 2#5 = s.reg 2#5
  status : out.reg 10#5 = 0
  pointers : PreservesPointers s out
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  bytes : memoryBytes32 out.mem (s.reg 12#5) = (hmacFinish input key).map UInt8.toBitVec
  frame : ∀ p, scope.protected p → ¬ (finishFrame s).Contains p → ¬ (finishOutput s).Contains p →
    out.mem.cells p = s.mem.cells p

private def serial {base : Addr} {s : CPU} {inner : ByteList} {key : HmacKeyBlock} {extent : Nat}
    (c : FinishCall base s inner key extent) :=
  finish_execution_from_caller_status base s inner key extent c.pc c.layout c.accessible c.sizeBound
    c.lengthBound c.encoded c.keyAt c.resources c.sha c.code.loaded c.code.aligned c.code.executable
    c.stackAvailable c.stackRead c.stackWrite c.keyAligned c.keyRead c.returnAligned

structure FinishSailInvocation (base : Addr) where
  state : CPU
  machine : Machine
  input : ByteList
  extent : Nat
  key : HmacKeyBlock
  caller : FinishCall base state input key extent
  outputKey : (finishOutput state).Disjoint (finishKey state)
  board : ScalarBoard machine
  original : StateAgrees machine state
  code : FinishSailCode base state
  shaRead : ∀ p, (callerImage (shaAddress base)).Contains p → state.mem.canRead p 1 = true
  placement : FinishSailPlacement base
  ram : ∀ p, (finishSailBorrow base state extent).protected p → 0x80000000 ≤ p.toNat ∧ p.toNat < 0x100000000

abbrev FinishSailInvocation.Environment {base : Addr} (c : FinishSailInvocation base) :=
  FinishSailEnvironment (finishSailBorrow base c.state c.extent)

def FinishSailInvocation.Execution {base : Addr} (c : FinishSailInvocation base)
    (env : c.Environment) (tick : Nat) (out : CPU) (machine : Machine) (trace : List (List Access)) : Prop :=
  LinkedSailRun base env.schedule tick c.machine c.state trace machine out ∧
    FinishOwned base (finishSailBorrow base c.state c.extent) trace ∧
    FinishTrace base c.state c.input c.key trace ∧
    trace.getLast? = some [.fetch (routineAddress base finish + 0xd8#64) 2]

def FinishSailInvocation.Result {base : Addr} (c : FinishSailInvocation base) (out : CPU) (machine : Machine) : Prop :=
  FinishSailResult c.state out c.input c.key (finishSailBorrow base c.state c.extent) ∧
    StateAgrees machine out ∧ SystemRegistersAgree c.machine machine

def finishSerialEnvironment {base : Addr} (c : FinishSailInvocation base) : c.Environment where
  schedule := ⟨fun _ s => s.mem, fun _ _ _ _ => rfl⟩
  effect _ _ := ⟨fun _ => False, fun _ => False, fun _ => False, fun _ => False⟩
  allowed _ _ := ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

def FinishSailSamePublic {base : Addr} (c d : FinishSailInvocation base) : Prop :=
  c.state.reg 2#5 = d.state.reg 2#5 ∧ c.state.reg 1#5 = d.state.reg 1#5 ∧
    c.state.reg 10#5 = d.state.reg 10#5 ∧ c.state.reg 11#5 = d.state.reg 11#5 ∧
    c.state.reg 12#5 = d.state.reg 12#5 ∧
    c.input.offset = d.input.offset ∧ c.input.bytes.size = d.input.bytes.size

def FinishSailReference : Prop :=
  ∀ {base} (c : FinishSailInvocation base),
    ∃ out machine trace, c.Execution (finishSerialEnvironment c) 0 out machine trace ∧
      c.Result out machine ∧ trace.length ≤ finishStepBound c.input.bytes.size ∧
      ∀ p, ¬ (finishFrame c.state).Contains p → ¬ (finishOutput c.state).Contains p →
        out.mem.cells p = c.state.mem.cells p

def FinishSailConcurrency : Prop :=
  ∀ {base} (c : FinishSailInvocation base) (env : c.Environment) (tick : Nat),
    ∃ out machine trace, c.Execution env tick out machine trace ∧ c.Result out machine

def FinishSailPublicPair : Prop :=
  ∀ {base} (c d : FinishSailInvocation base) (_ : FinishSailSamePublic c d)
    (envC : c.Environment) (envD : d.Environment) (tickC tickD : Nat),
    ∃ outC outD finalC finalD trace, c.Execution envC tickC outC finalC trace ∧ d.Execution envD tickD outD finalD trace ∧
      c.Result outC finalC ∧ d.Result outD finalD ∧ outC.pc = outD.pc

def FinishSailCount : Prop :=
  ∀ {base} (c : FinishSailInvocation base),
    ∃ steps : Nat, steps ≤ finishStepBound c.input.bytes.size ∧
      ∀ (d : FinishSailInvocation base) (_ : FinishSailSamePublic c d) (env : d.Environment) (tick : Nat),
        ∃ out machine trace, d.Execution env tick out machine trace ∧ trace.length = steps

def FinishSailDisclosure : Prop :=
  ∀ {base} (c : FinishSailInvocation base) (env : c.Environment) (tick : Nat)
    {out machine trace} (_ : c.Execution env tick out machine trace),
    ∀ event ∈ trace, ∀ a ∈ event, CallAccess (finishSailBorrow base c.state c.extent) (memoryEvent a)

def FinishSailEffects : Prop :=
  ∀ {base} (c : FinishSailInvocation base) (env : c.Environment) (tick : Nat)
    {out machine trace} (_ : c.Execution env tick out machine trace),
    ∀ event ∈ trace, ∀ a ∈ event,
      (∀ s i, ¬DataRace (memoryEvent a) (env.effect i s)) ∧
      (∀ p, ¬(memoryEvent a).releases p ∧ ¬(memoryEvent a).changesProtection p)

def narrowRequirements : Stateless.Requirements where
  referenceAndSafety := FinishSailReference
  concurrentExecution := FinishSailConcurrency
  publicControlAndAddresses := FinishSailPublicPair
  permittedDisclosures := FinishSailDisclosure
  instructionTiming := FinishSailPublicPair ∧ FinishSailCount
  leafAndEffects := FinishSailEffects

private theorem epilogue_is_last {base : Addr} {s : CPU} {inner : ByteList} {k0 : HmacKeyBlock}
    {trace : List (List Access)} (shape : FinishTrace base s inner k0 trace) :
    trace.getLast? = some [.fetch (routineAddress base finish + 0xd8#64) 2] := by
  obtain ⟨_, _, _, _, _, _, _, rfl⟩ := shape
  simp only [epilogueEvents, List.append_assoc, List.getLast?_append, List.getLast?_cons_cons,
    List.getLast?_singleton, BitVec.add_assoc, BitVec.reduceAdd, Option.some_or]

private theorem real_run {base : Addr} (c : FinishSailInvocation base) (env : c.Environment) (tick : Nat) :
    ∃ out machine trace, c.Execution env tick out machine trace ∧ c.Result out machine ∧
      FinishTrace base c.state c.input c.key trace ∧ trace.length ≤ finishStepBound c.input.bytes.size := by
  obtain ⟨serialOut, trace, run, bound, sp, pc, saved, bytes, frame, shape, status, pointers⟩ := serial c.caller
  have owned := finish_trace_owned c.caller shape
  obtain ⟨out, scheduled, agreement⟩ := run.scheduled env.schedule tick (BorrowAgreement.refl _ _)
    (fun e he a ha => within_scope (owned e he a ha).1)
    (fun j hj => .inl (.inl (.inl (Crypto.ARM64.Imported.caller_region_contains_offset _
      c.placement.sha_valid j (Nat.lt_of_lt_of_le hj (by change codeEnd ≤ image.size; decide +kernel))))))
  have reg (r : Reg) : out.reg r = serialOut.reg r := by
    unfold CPU.reg
    rw [← agreement.registers]
  have bytesAgree : memoryBytes32 out.mem (c.state.reg 12#5) =
      memoryBytes32 serialOut.mem (c.state.reg 12#5) := by
    apply Vector.ext
    intro i hi
    simp only [memoryBytes32, Vector.getElem_ofFn]
    have valid : (finishOutput c.state).Valid := by
      have unchanged : finishOutput (c.state.put 2#5 (c.state.reg 2#5 - 240#64)) = finishOutput c.state := by
        simp (config := { decide := true }) only [finishOutput, reg_put, if_false]
      exact unchanged ▸ c.caller.resources.outputValid
    have cell := Crypto.ARM64.Imported.caller_region_contains_offset _ valid i hi
    exact read8_same _ (agreement.memory _ (.inr (.inr cell))).symm
  have result : FinishSailResult c.state out c.input c.key (finishSailBorrow base c.state c.extent) :=
    ⟨agreement.pc.symm.trans pc, (reg _).trans sp, (reg _).trans status, (fun r hr => (reg r).trans (pointers r hr)), fun i => (reg _).trans (saved i),
      bytesAgree.trans bytes, fun p own offStack offMac => (agreement.memory p own).symm.trans (frame p offStack offMac)⟩
  have placed := scheduled.finish_placed c.board c.code c.placement (fun _ h => .inl (.inl h)) c.ram owned
  obtain ⟨machine, actual, view, system⟩ := placed.observed c.board (fun _ _ => rfl) c.original
  exact ⟨out, machine, trace, ⟨actual, owned, shape, epilogue_is_last shape⟩, ⟨result, view, system⟩, shape, bound⟩

private theorem matching_trace {base : Addr} {c d : FinishSailInvocation base} {traceC traceD : List (List Access)}
    (same : FinishSailSamePublic c d) (l : FinishTrace base c.state c.input c.key traceC)
    (r : FinishTrace base d.state d.input d.key traceD) : traceC = traceD := by
  obtain ⟨sp, _, input, key, out, offset, count⟩ := same
  exact finish_same_trace l r (c.caller.pc.trans d.caller.pc.symm) sp input key out offset count

private theorem public_pair : FinishSailPublicPair := by
  intro base c d same envC envD tickC tickD
  obtain ⟨outC, finalC, traceC, left, resultC, shapeC, _⟩ := real_run c envC tickC
  obtain ⟨outD, finalD, traceD, right, resultD, shapeD, _⟩ := real_run d envD tickD
  have equal := matching_trace same shapeC shapeD
  subst traceD
  exact ⟨outC, outD, finalC, finalD, traceC, left, right, resultC, resultD,
    resultC.1.returnPC.trans (same.2.1.trans resultD.1.returnPC.symm)⟩

private theorem serial_steps {base : Addr} {s out : CPU} {trace : List (List Access)}
    (run : ProgramExecution base s trace out) {scope : BorrowScope} (env : FinishSailEnvironment scope)
    (identity : ∀ tick st, env.schedule.advance tick st = st.mem) (tick : Nat) :
    ScheduledExecution base env.schedule tick s trace out := by
  induction run generalizing tick with
  | nil => exact .nil _ _
  | @cons s next out event trace head _ ih =>
    have unchanged : s.write (env.schedule.advance tick s) = s := by
      rw [identity]
      cases s
      rfl
    exact .cons (unchanged.symm ▸ head) (ih (tick + 1))

private theorem full_reference : FinishSailReference := by
  intro base c
  obtain ⟨out, trace, run, bound, sp, pc, saved, bytes, frame, shape, status, pointers⟩ := serial c.caller
  have owned := finish_trace_owned c.caller shape
  have scheduled := serial_steps run (finishSerialEnvironment c) (fun _ _ => rfl) 0
  have placed := scheduled.finish_placed c.board c.code c.placement (fun _ h => .inl (.inl h)) c.ram owned
  obtain ⟨machine, actual, view, system⟩ := placed.observed c.board (fun _ _ => rfl) c.original
  exact ⟨out, machine, trace, ⟨actual, owned, shape, epilogue_is_last shape⟩, ⟨⟨pc, sp, status, pointers, saved, bytes, fun p _ => frame p⟩,
    view, system⟩, bound, frame⟩

theorem narrow_equal : Stateless.Equal narrowRequirements where
  referenceAndSafety := full_reference
  concurrentExecution := by
    intro base c env tick
    obtain ⟨out, machine, trace, run, result, _, _⟩ := real_run c env tick
    exact ⟨out, machine, trace, run, result⟩
  publicControlAndAddresses := public_pair
  permittedDisclosures := by
    intro base c env tick out machine trace run event member a present
    exact (run.2.1 event member a present).1
  instructionTiming := by
    refine ⟨public_pair, ?_⟩
    intro base c
    obtain ⟨_, _, trace, _, _, shape, bound⟩ := real_run c (finishSerialEnvironment c) 0
    refine ⟨trace.length, bound, ?_⟩
    intro d same env tick
    obtain ⟨out, machine, otherTrace, run, _, otherShape, _⟩ := real_run d env tick
    exact ⟨out, machine, otherTrace, run, congrArg List.length (matching_trace same shape otherShape).symm⟩
  leafAndEffects := by
    intro base c env tick out machine trace run event member a present
    have owned := (run.2.1 event member a present).1
    exact ⟨fun s i => borrow_accesses_race_free _ _ _ owned (env.allowed i s),
      fun p => ⟨owned.2.2.1 p, owned.2.2.2 p⟩⟩

end Crypto.HMACSHA256.RISCV64.hmac_finish
