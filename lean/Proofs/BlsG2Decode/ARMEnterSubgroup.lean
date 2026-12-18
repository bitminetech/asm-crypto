import Proofs.BlsG2Decode.ARMParserResult
import Proofs.BlsG2Decode.ARMSubgroupBridge
import Proofs.BlsG2Decode.ARMSubgroupAdmission

set_option maxRecDepth 17500
set_option maxHeartbeats 6800000

namespace Crypto.BlsG2Decode.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsG2Uncompress.ARM64 (inputBytes setupEvents)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister)

def subgroupPrefix (base : Address) (s : State) (parserEvents : List InstructionObservation) :=
  ((parserPrefix base s.sp ++ parserEvents) ++
    [⟨base + 48#64, base + 52#64, s.sp - 400#64, s.sp - 400#64, []⟩]) ++
  (setupEvents (s.sp - 400#64) (base + 52#64) 2 ++
    [⟨base + 60#64, subgroupBase base, s.sp - 400#64, s.sp - 400#64, []⟩])

structure PhysicalSubgroupEntry (base : Address) (origin u : State)
    (parserEvents : List InstructionObservation) (point : BlsG2Neg.Point) : Prop where
  path : LinkedExecution (imageAt base) origin (subgroupPrefix base origin parserEvents) u
  entry : u.pc = subgroupBase base
  position : u.sp = origin.sp - 400#64
  argument : u.readReg64 .x0 = u.sp
  result : u.readReg64 .x1 = u.sp + 288#64
  output : u.readReg64 .x20 = (outputPoint origin).base
  link : u.readReg64 .lr = base + 64#64
  live : u.status = .Running
  platform : BlsG2MulNegX.ARM64.Platform origin u
  point : BlsG2Double.readPoint u.mem (u.readReg64 .x0) = point
  frame : ∀ p, ¬ (stack origin).Contains p → u.mem.cells p = origin.mem.cells p
  saved : ∀ p, (savedSlot origin).Contains p → u.mem.cells p = (frameMem origin 96#64).cells p

theorem PhysicalSubgroupEntry.atPredicate {base : Address} {s t : State} {events} {p : BlsG2Neg.Point}
    (entry : PhysicalSubgroupEntry base s t events p)
    (parsed : BlsG2Uncompress.reference (inputBytes s) = some p) :
    AtPredicate base s t (subgroupPrefix base s events) p :=
  ⟨⟨entry.position, entry.argument, entry.result⟩, entry.path, entry.entry, entry.live,
    entry.link, parsed, entry.point, entry.frame⟩

theorem enter_subgroup {base : Address} {s parsed : State} {events} {p : BlsG2Neg.Point}
    {entry : State}
    (res : ParserResources base s)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem)
    (started : ParserStarted base s entry)
    (path : LinkedExecution (imageAt base) entry events parsed)
    (finished : ParserFinished s entry parsed (base + 48#64))
    (accepted : BlsG2Uncompress.reference (inputBytes s) = some p) :
    ∃ u, PhysicalSubgroupEntry base s u events p := by
  have valid := stack_valid res.stackAvailable
  have status : parsed.readReg64 .x0 = 0#64 := by
    rw [finished.status, BlsG2Uncompress.status, accepted]
    rfl
  let args := parsed.setPC (base + 52#64)
  have toParser := started.path.append path
  have route : LinkedExecution (imageAt base) parsed
      [⟨parsed.pc, args.pc, parsed.sp, parsed.sp, []⟩] args := by
    simpa only [status, parserNext, show (0#64 != 0#64) = false from rfl, Bool.false_eq_true, if_false] using
      parser_branch finished.returned finished.live (toParser.keeps_code loaded)
  have toArgs := toParser.append route
  obtain ⟨u, enterPath, entered⟩ := launch_subgroup
    (show args.pc = base + 52#64 from rfl) finished.live (toArgs.keeps_code loaded)
  have joined := toArgs.append enterPath
  have stackPos := finished.stack.trans started.stack
  have retPC : args.pc = base + 52#64 := rfl
  have argsSP : args.sp = s.sp - 400#64 := stackPos
  rw [finished.returned, retPC, argsSP, stackPos] at joined
  have placed := entered.stack.trans argsSP
  have source : u.readReg64 .x0 = u.sp := entered.point
  have dest : u.readReg64 .x1 = u.sp + 288#64 := entered.flag
  have outPointer := finished.saved ⟨3, by decide⟩
  rw [show savedRegister 3 = Arm64.Reg.x20 from rfl] at outPointer
  have parserMemory : u.mem = parsed.mem := entered.memory
  refine ⟨u, ⟨joined, entered.pc, placed, source, dest,
    entered.output.trans (outPointer.trans started.output), entered.link, entered.live,
    finished.platform.trans ((pc_platform parsed _).trans entered.platform), ?_, ?_, ?_⟩⟩
  · rw [source, entered.stack, parserMemory]
    exact (congrArg (BlsG2Double.readPoint parsed.mem) (finished.stack.trans started.result.symm)).trans
      (finished.point p accepted)
  · intro a away
    have work := parser_stack started.stack
    have point := parser_output started.stack started.result
    rw [parserMemory, finished.frame a]
    · exact started.frame a (fun held => away
        (regionSlice_inside _ _ _ valid (by change 3792 + 96 ≤ 3888; decide) a held))
    · rw [work]
      exact fun held => away (regionSlice_inside _ _ _ valid (by change 1664 + 1824 ≤ 3888; decide) a held)
    · rw [point]
      exact fun held => away (regionSlice_inside _ _ _ valid (by change 3488 + 288 ≤ 3888; decide) a held)
  · intro a held
    rw [parserMemory, finished.frame a, started.memory]
    · rw [parser_stack started.stack]
      exact fun hit => regionSlices_disjoint _ _ _ _ _ valid (by decide : 1664 + 1824 ≤ 3792)
        (by change 3792 + 96 ≤ 3888; decide) a ⟨hit, held⟩
    · rw [parser_output started.stack started.result]
      exact fun hit => regionSlices_disjoint _ _ _ _ _ valid (by decide : 3488 + 288 ≤ 3792)
        (by change 3792 + 96 ≤ 3888; decide) a ⟨hit, held⟩

theorem subgroup_prefix_count (base : Address) (s : State) (events : List InstructionObservation) :
    (subgroupPrefix base s events).length = events.length + 16 := by
  simp only [subgroupPrefix, List.length_append, List.length_cons, List.length_nil]
  have entryCount : (parserPrefix base s.sp).length = 12 := rfl
  have argumentCount : (setupEvents (s.sp - 400#64) (base + 52#64) 2).length = 2 := rfl
  rw [entryCount, argumentCount]
  omega

#print axioms PhysicalSubgroupEntry.atPredicate
#print axioms enter_subgroup
#print axioms subgroup_prefix_count

end Crypto.BlsG2Decode.ARM64
