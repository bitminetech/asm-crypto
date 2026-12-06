import Proofs.BlsFpSqrt.ARMSquareOperands
import Proofs.BlsFpMul.ARMPath

namespace Crypto.BlsFpSqrt.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Mul (toFp fromFp)
open EthLib.Cryptography.Bls (Fp)
open Crypto.BlsFpMul.ARM64 (frameMemory frameAddress tableInput)
open Crypto.BlsFp2Mul (read_field_written)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)

def squareValue (s : State) : Nat :=
  let root := Fp.powNat (toFp (inputValue s)) exponent
  fromFp (root * root)

structure Squared {base : Address} (c : Invocation base) (before out : State) : Prop where
  pc : out.pc = base + 68#64
  stack : out.sp = candidateAt c.cpu
  destination : out.readReg64 .x19 = (outputArea c.cpu).base
  retainedInput : out.readReg64 .x20 = (inputArea c.cpu).base
  result : (readWords out.mem (squareArea c.cpu).base).value = squareValue c.cpu
  live : out.status = .Running
  frame : ∀ p, ¬(squareSpill c.cpu).Contains p → ¬(squareArea c.cpu).Contains p →
    out.mem.cells p = before.mem.cells p

private theorem square_reference {base : Address} (c : Invocation base) {s : State}
    (pow : Powered c s) {result : Crypto.BlsFpNeg.Words}
    (computed : result.value = Crypto.BlsFpMul.referenceValue
      (tableInput (squareEntry s).mem ((squareEntry s).readReg64 .x1)).value
      (tableInput (squareEntry s).mem ((squareEntry s).readReg64 .x2)).value) :
    result.value = squareValue c.cpu := by
  obtain ⟨_, left, right⟩ := square_pointers c pow
  rw [computed, left, right, (square_entry s pow.pc).memory]
  change Crypto.BlsFpMul.referenceValue (readWords s.mem (candidateArea c.cpu).base).value
    (readWords s.mem (candidateArea c.cpu).base).value = _
  rw [pow.value]
  exact (Crypto.BlsFpPow.encoded_product _ _).symm

structure SquareTrace {base : Address} (s out : State) (events : List InstructionObservation) : Prop where
  observed : ∃ first child,
    Replay (imageAt base .sqrt) s squareArguments first (runDecoded squareArguments s) ∧
    Replay (imageAt base .multiply) (squareEntry s) Crypto.BlsFpMul.ARM64.code child out ∧
    events = (first ++ [instructionObservation squareCall (runDecoded squareArguments s)]) ++ child

set_option maxRecDepth 12000 in
theorem square_detailed {base : Address} (c : Invocation base) {s : State} (pow : Powered c s)
    {events : List InstructionObservation} (walk : LinkedExecution (imageAt base) c.cpu events s) :
    ∃ out traces, LinkedExecution (imageAt base) s traces out ∧ Squared c s out ∧
      SquareTrace (base := base) s out traces := by
  obtain ⟨callEvents, arguments, reached⟩ := square_call_detailed c pow (walk.keeps_code (c.loaded .sqrt))
  let t := squareEntry s
  have h := square_entry s pow.pc
  have ops := square_operands c pow (walk.append reached)
  let out := Crypto.BlsFpMul.ARM64.run t
  obtain ⟨result, value, memory, pc, stack, live, destination, source, _, _⟩ :=
    Crypto.BlsFpMul.ARM64.serial t ops
  change out.mem = Crypto.BlsFpNeg.ARM64.writeWords (frameMemory t) (t.readReg64 .x0) result at memory
  have running : out.status = .Running := live.trans (h.live.trans pow.live)
  have childLoaded := (walk.append reached).keeps_code (c.loaded .multiply)
  have pcAt : t.pc = mulAt base + BitVec.ofNat 64 0 := by simpa only [BitVec.add_zero] using h.pc
  obtain ⟨childEvents, childWalk⟩ := Crypto.Poly1305.ARM64.fragment_replay
    Crypto.BlsFpMul.ARM64.image_decodes pcAt childLoaded running
  have child := replay_linked (imageAt := imageAt base) (routine := Image.multiply) childWalk Crypto.BlsFpMul.ARM64.allowedCode
  have dst : t.readReg64 .x0 = (squareArea c.cpu).base := (square_pointers c pow).1
  have written : (readWords out.mem (squareArea c.cpu).base).value = result.value := by
    rw [memory, dst, read_field_written]
  refine ⟨out, _, reached.append child, ⟨pc.trans h.link, stack.trans (h.stack.trans pow.stack),
    destination.trans (h.destination.trans pow.destination), source.trans (h.retainedInput.trans pow.retainedInput),
    written.trans (square_reference c pow value), running, ?_⟩, ⟨_, _, arguments, childWalk, rfl⟩⟩
  intro p outsideSpill outsideOutput
  have spillValid := (stack_subset c 912 32 (by decide)).1
  have outputValid := (stack_subset c 992 48 (by decide)).1
  have spillDelta := caller_outside_delta _ spillValid p outsideSpill
  have outputDelta := caller_outside_delta _ outputValid p outsideOutput
  have spilled : (frameMemory t).cells p = t.mem.cells p := by
    have baseAt : t.sp - 32#64 = (squareSpill c.cpu).base := square_frame c pow
    rw [frameMemory, baseAt]
    exact writeWords_outside _ _ _ _ _ spillDelta
  rw [memory, dst]
  exact (writeWords_outside _ _ _ _ _ outputDelta).trans (spilled.trans (congrArg (·.cells p) h.memory))

theorem square_completed {base : Address} (c : Invocation base) {s : State} (pow : Powered c s)
    {events : List InstructionObservation} (walk : LinkedExecution (imageAt base) c.cpu events s) :
    ∃ out traces, LinkedExecution (imageAt base) s traces out ∧ Squared c s out := by
  obtain ⟨out, traces, path, result, _⟩ := square_detailed c pow walk
  exact ⟨out, traces, path, result⟩

end Crypto.BlsFpSqrt.ARM64
