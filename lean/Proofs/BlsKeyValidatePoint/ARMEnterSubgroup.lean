import Proofs.BlsKeyValidatePoint.ARMSubgroupJoin
import Proofs.BlsKeyValidatePoint.ARMFinite

set_option maxRecDepth 17500
set_option maxHeartbeats 6800000

namespace Crypto.BlsKeyValidatePoint.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsG1Uncompress.ARM64 (inputBytes setupEvents)
open Crypto.BlsFp2Inverse.ARM64 (keeps_read)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister)

def checkedPointPrefix (base : Address) (s : State) (parserEvents : List InstructionObservation)
    (ok : Bool) :=
  ((parserPrefix base s.sp ++ parserEvents) ++
    [⟨base + 48#64, base + 52#64, s.sp - 256#64, s.sp - 256#64, []⟩]) ++
  finiteTrace base (s.sp - 256#64) ok

def subgroupPrefix (base : Address) (s : State) (parserEvents : List InstructionObservation) :=
  checkedPointPrefix base s parserEvents true ++
  (setupEvents (s.sp - 256#64) (base + 104#64) 2 ++
    [⟨base + 112#64, subgroupBase base, s.sp - 256#64, s.sp - 256#64, []⟩])

structure CheckedPoint (base : Address) (s parsed u : State) (events : List InstructionObservation)
    (ok : Bool) : Prop where
  path : LinkedExecution (imageAt base) s (checkedPointPrefix base s events ok) u
  pc : u.pc = base + finiteNext ok
  stack : u.sp = s.sp - 256#64
  memory : u.mem = parsed.mem
  live : u.status = .Running
  output : u.readReg64 .x20 = parsed.readReg64 .x20

theorem check_point {base : Address} {s parsed : State} {events} {p : BlsG1Neg.Point}
    {entry : ParserInvocation (parserBase base)}
    (res : ParserResources base s)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem)
    (started : ParserStarted s entry)
    (path : LinkedExecution (imageAt base) entry.cpu events parsed)
    (finished : ParserFinished s entry.cpu parsed (base + 48#64))
    (accepted : BlsG1Uncompress.reference (inputBytes s) = some p) :
    ∃ u, CheckedPoint base s parsed u events (finite p) := by
  have valid := stack_valid res.stackAvailable
  have status : parsed.readReg64 .x0 = 0#64 := by
    rw [finished.status, BlsG1Uncompress.status, accepted]
    rfl
  let probe := parsed.setPC (base + 52#64)
  have toParser := started.path.append path
  have route : LinkedExecution (imageAt base) parsed
      [⟨parsed.pc, probe.pc, parsed.sp, parsed.sp, []⟩] probe := by
    simpa only [status, parserNext, show (0#64 != 0#64) = false from rfl, Bool.false_eq_true, if_false] using
      parser_branch finished.returned finished.live (toParser.keeps_code loaded)
  have toProbe := toParser.append route
  have stackPos := finished.stack.trans started.stack
  have read : BlsFpSub.ARM64.Reads probe.mem (probe.sp + 96#64) := by
    intro i
    have bound : i.val * 8 + 8 ≤ 48 := by have := i.isLt; omega
    have position : probe.sp + 96#64 = (regionSlice (stack s) 2480 48).base := by
      change parsed.sp + 96#64 = _
      rw [stackPos]
      unfold regionSlice stack
      bv_omega
    rw [position]
    exact caller_region_read _ _ (regionSlice_valid _ _ _ valid (by change 2480 + 48 ≤ 2640; decide))
      (fun a here => keeps_read toProbe _ _ (res.stackRead a
        (regionSlice_inside _ _ _ valid (by change 2480 + 48 ≤ 2640; decide) a here))) (i.val * 8) 8 bound
  have point : BlsG1Double.readPoint probe.mem probe.sp = p :=
    (congrArg (BlsG1Double.readPoint parsed.mem) (finished.stack.trans started.result.symm)).trans
      (finished.point p accepted)
  obtain ⟨u, gate, effect⟩ :=
    finite_path (show probe.pc = base + 52#64 from rfl) finished.live (toProbe.keeps_code loaded) read
  rw [point] at gate effect
  have pre := toProbe.append gate
  have probePC : probe.pc = base + 52#64 := rfl
  have probeSP : probe.sp = s.sp - 256#64 := stackPos
  rw [finished.returned, probePC, probeSP, stackPos] at pre
  exact ⟨u, ⟨pre, effect.pc, effect.sp.trans probeSP, effect.mem, effect.live, effect.output⟩⟩

structure PhysicalSubgroupEntry (base : Address) (origin u : State)
    (parserEvents : List InstructionObservation) (point : BlsG1Neg.Point) : Prop where
  path : LinkedExecution (imageAt base) origin (subgroupPrefix base origin parserEvents) u
  entry : u.pc = subgroupBase base
  position : u.sp = origin.sp - 256#64
  argument : u.readReg64 .x0 = u.sp
  result : u.readReg64 .x1 = u.sp + 144#64
  output : u.readReg64 .x20 = (outputPoint origin).base
  link : u.readReg64 .lr = base + 116#64
  live : u.status = .Running
  point : BlsG1Double.readPoint u.mem (u.readReg64 .x0) = point
  frame : ∀ p, ¬ (stack origin).Contains p → u.mem.cells p = origin.mem.cells p
  saved : ∀ p, (savedSlot origin).Contains p → u.mem.cells p = (frameMem origin 96#64).cells p

theorem enter_subgroup {base : Address} {s parsed : State} {events} {p : BlsG1Neg.Point}
    {entry : ParserInvocation (parserBase base)}
    (res : ParserResources base s)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem)
    (started : ParserStarted s entry)
    (path : LinkedExecution (imageAt base) entry.cpu events parsed)
    (finished : ParserFinished s entry.cpu parsed (base + 48#64))
    (accepted : BlsG1Uncompress.reference (inputBytes s) = some p)
    (nonzero : finite p = true) :
    ∃ u, PhysicalSubgroupEntry base s u events p := by
  have valid := stack_valid res.stackAvailable
  obtain ⟨args, checked⟩ := check_point res loaded started path finished accepted
  rw [nonzero] at checked
  obtain ⟨u, enterPath, entered⟩ := launch_subgroup
    checked.pc checked.live (checked.path.keeps_code loaded)
  have joined := checked.path.append enterPath
  rw [checked.stack] at joined
  have placed := entered.stack.trans checked.stack
  have source : u.readReg64 .x0 = u.sp := entered.point
  have dest : u.readReg64 .x1 = u.sp + 144#64 := entered.flag
  have outPointer := finished.saved ⟨3, by decide⟩
  rw [show savedRegister 3 = Arm64.Reg.x20 from rfl] at outPointer
  have parserMemory : u.mem = parsed.mem := entered.memory.trans checked.memory
  refine ⟨u, ⟨joined, entered.pc, placed, source, dest,
    entered.output.trans (checked.output.trans (outPointer.trans started.output)), entered.link, entered.live, ?_, ?_, ?_⟩⟩
  · rw [source, entered.stack, parserMemory, checked.stack, ← finished.stack.trans started.stack]
    exact (congrArg (BlsG1Double.readPoint parsed.mem) (finished.stack.trans started.result.symm)).trans
      (finished.point p accepted)
  · intro a away
    have work := parser_stack started.stack
    have point := parser_output started.stack started.result
    rw [parserMemory, finished.frame a]
    · exact started.frame a (fun held => away
        (regionSlice_inside _ _ _ valid (by change 2544 + 96 ≤ 2640; decide) a held))
    · rw [work]
      exact fun held => away (regionSlice_inside _ _ _ valid (by change 944 + 1440 ≤ 2640; decide) a held)
    · rw [point]
      exact fun held => away (regionSlice_inside _ _ _ valid (by change 2384 + 144 ≤ 2640; decide) a held)
  · intro a held
    rw [parserMemory, finished.frame a, started.memory]
    · rw [parser_stack started.stack]
      exact fun hit => regionSlices_disjoint _ _ _ _ _ valid (by decide : 944 + 1440 ≤ 2544)
        (by change 2544 + 96 ≤ 2640; decide) a ⟨hit, held⟩
    · rw [parser_output started.stack started.result]
      exact fun hit => regionSlices_disjoint _ _ _ _ _ valid (by decide : 2384 + 144 ≤ 2544)
        (by change 2544 + 96 ≤ 2640; decide) a ⟨hit, held⟩

theorem subgroup_prefix_count (base : Address) (s : State) (events : List InstructionObservation) :
    (subgroupPrefix base s events).length = events.length + 29 := by
  simp only [subgroupPrefix, checkedPointPrefix, List.length_append, List.length_cons, List.length_nil, finiteTrace_length]
  have entryCount : (parserPrefix base s.sp).length = 12 := rfl
  have argumentCount : (setupEvents (s.sp - 256#64) (base + 104#64) 2).length = 2 := rfl
  rw [entryCount, argumentCount]
  omega

end Crypto.BlsKeyValidatePoint.ARM64
