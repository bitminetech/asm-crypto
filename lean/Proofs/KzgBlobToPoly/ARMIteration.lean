import Proofs.KzgBlobToPoly.ARMIterationEntry
import Proofs.KzgBlobToPoly.ARMParserEffect

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.ARM64

open Arm64 (State Reg)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint)
open Crypto.Kzg.FrFromBytes (parse status)
open Crypto.Kzg.FrFromBytes.ARM64 (encode outputRegion stackRegion)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

def outputAt {base : Word} (c : Invocation base) (i : Nat) :=
  valueArea (c.cpu.readReg64 .x2) c.n i

def inputAt {base : Word} (c : Invocation base) (i : Nat) :=
  valueArea (c.cpu.readReg64 .x0) c.n i

def savedArea (s : State) := regionSlice (frameArea s) 128 96

structure Iteration {base : Word} (c : Invocation base) (s out : State) (i : Nat)
    (events : List InstructionObservation) : Prop where
  path : LinkedExecution (imageAt base) s events out
  bounded : events.length ≤ 273
  returned : out.pc = base + 64#64
  live : out.status = .Running
  stack : out.sp = s.sp
  output : out.readReg64 .x19 = s.readReg64 .x19
  input : out.readReg64 .x20 = s.readReg64 .x20
  count : out.readReg64 .x21 = s.readReg64 .x21
  index : out.readReg64 .x22 = s.readReg64 .x22
  vectors : out.vregs = s.vregs
  fpsr : out.fpsr = s.fpsr
  tls : out.tpidrEl0 = s.tpidrEl0
  platformRegister : out.readReg64 .x18 = s.readReg64 .x18
  status : out.readReg64 .x0 = status (digestAt s.mem (inputAt c i).base)
  bytes : match parse (digestAt s.mem (inputAt c i).base) with
    | some expected => encode (readLimbs out.mem (outputAt c i).base) = expected
    | none => ∀ p, (outputAt c i).Contains p → out.mem.cells p = s.mem.cells p
  frame : ∀ p, ¬(regionSlice (frameArea c.cpu) 0 128).Contains p →
    ¬(outputAt c i).Contains p → out.mem.cells p = s.mem.cells p
  observation : ∃ (h : Parser.Passing (parserBase base) (callState s))
    (child : List InstructionObservation), Parser.Trace (Parser.projected h) child ∧
      events = preparationTrace s ++ child

theorem Iteration.keeps_saved {base : Word} {c : Invocation base} {s out : State} {i : Nat}
    {events : List InstructionObservation} (done : Iteration c s out i events)
    (index : i < c.n) (p : Word) (held : (savedArea c.cpu).Contains p) :
    out.mem.cells p = s.mem.cells p := by
  apply done.frame p
  · intro inside
    exact regionSlices_disjoint _ 0 128 128 96 c.frame_valid (by decide)
      (by change 128 + 96 ≤ 224; decide) p ⟨inside, held⟩
  · intro inside
    exact c.stackOutput p ⟨regionSlice_inside _ 128 96 c.frame_valid
      (by change 128 + 96 ≤ 224; decide) p held, value_inside c.outputValid index p inside⟩

theorem Iteration.keeps_fixed {base : Word} {c : Invocation base} {s out : State} {i : Nat}
    {events : List InstructionObservation} (done : Iteration c s out i events)
    (index : i < c.n) (r : Region) (mem : r ∈ fixedRegions base c.cpu) (p : Word) (held : r.Contains p) :
    out.mem.cells p = s.mem.cells p := by
  apply done.frame p
  · intro inside
    exact c.stackFixed r mem p ⟨regionSlice_inside _ 0 128 c.frame_valid
      (by change 0 + 128 ≤ 224; decide) p inside, held⟩
  · intro inside
    exact c.outputFixed r mem p ⟨value_inside c.outputValid index p inside, held⟩

theorem Iteration.keeps_input {base : Word} {c : Invocation base} {s out : State} {i : Nat}
    {events : List InstructionObservation} (done : Iteration c s out i events)
    (index : i < c.n) (p : Word) (held : (inputArea c.cpu c.n).Contains p) :
    out.mem.cells p = s.mem.cells p := by
  apply done.frame p
  · intro inside
    exact c.stackInput p ⟨regionSlice_inside _ 0 128 c.frame_valid
      (by change 0 + 128 ≤ 224; decide) p inside, held⟩
  · exact fun inside => c.outputInput p ⟨value_inside c.outputValid index p inside, held⟩

private theorem res_of_memory {base : Word} {c : Invocation base} {s t : State}
    (res : ParserResources c s) (eq : t.mem = s.mem) : ParserResources c t := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [eq]
  exact res.loaded
  exact res.stackReadable
  exact res.stackWritable
  exact res.outputWritable
  exact res.inputReadable
  exact res.fixedReadable
  exact res.radixMatch
  exact res.constantsMatch
  exact res.inverseMatch

private theorem call_platform (s : State) :
    (callState s).vregs = s.vregs ∧ (callState s).fpsr = s.fpsr ∧
    (callState s).tpidrEl0 = s.tpidrEl0 ∧ (callState s).readReg64 .x18 = s.readReg64 .x18 := by
  unfold callState call
  rw [Crypto.Poly1305.ARM64.call_state, arguments_effect, test_effect]
  exact ⟨rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem iteration {base : Word} {c : Invocation base} {s : State} {i : Nat}
    (point : Cursor c s i) (index : i < c.n) (res : ParserResources c s) :
    ∃ out events, Iteration c s out i events := by
  have ready := prepare point index res
  let bounds := passing ready.atParser index (res_of_memory res ready.memory)
  obtain ⟨child, out, run⟩ := Parser.execute bounds
  have effect := run.effect
  obtain ⟨prefixEvents, prefixBound, prefixPath, prefixTrace⟩ := ready.path
  have resultRegion : outputRegion (callState s) = outputAt c i := by
    unfold outputRegion outputAt
    rw [ready.atParser.output]
    rfl
  have childStack : stackRegion (callState s) = regionSlice (frameArea c.cpu) 0 128 := by
    change (⟨(callState s).sp - 128#64, 128⟩ : Region) = ⟨c.cpu.sp - 224#64 + 0#64, 128⟩
    rw [ready.atParser.stack, BitVec.sub_sub]
    simp only [BitVec.add_zero]; rfl
  have value := effect.bytes
  rw [ready.memory, ready.atParser.input, resultRegion] at value
  have returned := effect.returned.trans ready.atParser.link
  have read18 := effect.abi.x18_to_x30 ⟨18, by decide⟩ (by decide)
  have read19 := effect.abi.x18_to_x30 ⟨19, by decide⟩ (by decide)
  have read20 := effect.abi.x18_to_x30 ⟨20, by decide⟩ (by decide)
  have read21 := effect.abi.x18_to_x30 ⟨21, by decide⟩ (by decide)
  have read22 := effect.abi.x18_to_x30 ⟨22, by decide⟩ (by decide)
  have stable := call_platform s
  refine ⟨out, prefixEvents ++ child,
    prefixPath.append (lift_parser run.path), ?_, returned, effect.live,
    effect.abi.stack.trans (ready.atParser.stack.trans point.stack.symm),
    read19.trans ready.outReg, read20.trans ready.inReg, read21.trans ready.countReg,
    read22.trans ready.indexReg, effect.abi.vectors.trans stable.1, effect.abi.fpsr.trans stable.2.1,
    effect.abi.threadPointer.trans stable.2.2.1, read18.trans stable.2.2.2, ?_, value, ?_, ⟨bounds, child, run.trace, by rw [prefixTrace]⟩⟩
  · simp only [List.length_append, prefixBound]
    have bound := run.bounded
    omega
  · simpa only [ready.memory, ready.atParser.input, inputAt] using effect.status
  · intro p closedStack closedOut
    have same := effect.frame p (fun hit => closedStack (childStack ▸ hit)) (fun hit => closedOut (resultRegion ▸ hit))
    exact same.trans (congrArg (fun m : Arm64.Memory => m.cells p) ready.memory)

end Crypto.Kzg.BlobToPoly.ARM64
