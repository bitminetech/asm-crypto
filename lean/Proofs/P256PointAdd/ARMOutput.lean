import Proofs.P256PointAdd.ARMCopy
import Proofs.P256PointAdd.ARMExecute

namespace Crypto.P256.PointAdd.ARM64

open EthLib.Cryptography.Secp256r1 (Montgomery)

open Arm64 (State Memory)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (runDecoded caller_outside_delta)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs ReadBlock WriteBlock)
open Crypto.P256.PointLoad (kept_limbs)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_canWrite writeWords_outside decodedEvents decodedEvents_length)
open Crypto.Poly1305.ARM64 (run_append checkStraightLine fragment_replay checkStraightLine_permitted)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)

set_option maxRecDepth 17000
set_option maxHeartbeats 8500000

def toCoordinate (s : State) (i : Fin 3) : Region :=
  ⟨s.readReg64 .x19 + BitVec.ofNat 64 (32 * i.val), 32⟩

def fromLocal (s : State) (i : Fin 3) : Region :=
  ⟨s.sp + BitVec.ofNat 64 (192 + 32 * i.val), 32⟩

structure OutputFrame (s : State) : Prop where
  outputValid : ∀ i : Fin 3, (toCoordinate s i).Valid
  localsValid : ∀ i : Fin 3, (fromLocal s i).Valid
  localRead : ∀ i : Fin 3, ReadBlock s.mem (fromLocal s i).base
  outputWrite : ∀ i : Fin 3, WriteBlock s.mem (toCoordinate s i).base
  separate : ∀ i j : Fin 3, (toCoordinate s i).Disjoint (fromLocal s j)
  outputSeparate : ∀ i j : Fin 3, i ≠ j → (toCoordinate s i).Disjoint (toCoordinate s j)

def copyCoordinateOut (i : Fin 3) : List Arm64.Instr :=
  copyAt .output (BitVec.ofNat 12 (32 * i.val)) (BitVec.ofNat 12 (192 + 32 * i.val))

private theorem offsets (i : Fin 3) :
    (BitVec.ofNat 12 (32 * i.val)).zeroExtend 64 = BitVec.ofNat 64 (32 * i.val) ∧
    (BitVec.ofNat 12 (192 + 32 * i.val)).zeroExtend 64 = BitVec.ofNat 64 (192 + 32 * i.val) := by
  have all : ∀ j : Fin 3,
      (BitVec.ofNat 12 (32 * j.val)).zeroExtend 64 = BitVec.ofNat 64 (32 * j.val) ∧
      (BitVec.ofNat 12 (192 + 32 * j.val)).zeroExtend 64 = BitVec.ofNat 64 (192 + 32 * j.val) := by decide +kernel
  exact all i

structure CopiedOutput (s t : State) (i : Fin 3) : Prop where
  memory : t.mem = writeLimbs s.mem (toCoordinate s i).base (readLimbs s.mem (fromLocal s i).base)
  stack : t.sp = s.sp
  output : t.readReg64 .x19 = s.readReg64 .x19
  pc : t.pc = s.pc + 24#64
  status : t.status = s.status

theorem copy_out (i : Fin 3) (s : State) (frame : OutputFrame s) :
    CopiedOutput s (runDecoded (copyCoordinateOut i) s) i := by
  have src : sourceAt s .output (BitVec.ofNat 12 (192 + 32 * i.val)) = (fromLocal s i).base := by
    simp [sourceAt, fromLocal, (offsets i).2]
  have dst : targetAt s .output (BitVec.ofNat 12 (32 * i.val)) = (toCoordinate s i).base := by
    simp [targetAt, toCoordinate, (offsets i).1]
  have done := copied s .output (BitVec.ofNat 12 (32 * i.val)) (BitVec.ofNat 12 (192 + 32 * i.val))
    (src ▸ frame.localRead i) (dst ▸ frame.outputWrite i)
  exact ⟨by simpa only [src, dst] using done.memory, done.stack, done.outputAddress, done.pc, done.live⟩

theorem frame_after_out {s t : State} {i : Fin 3} (frame : OutputFrame s) (done : CopiedOutput s t i) :
    OutputFrame t := by
  have destination (j : Fin 3) : toCoordinate t j = toCoordinate s j := by
    simp [toCoordinate, done.output]
  have source (j : Fin 3) : fromLocal t j = fromLocal s j := by simp [fromLocal, done.stack]
  constructor
  · intro j
    exact (destination j).symm ▸ frame.outputValid j
  · intro j
    exact (source j).symm ▸ frame.localsValid j
  · intro j
    rw [source, done.memory]
    have access := frame.localRead j
    exact ⟨writeWords_canRead _ _ _ _ _ _ access.first,
      writeWords_canRead _ _ _ _ _ _ access.second,
      writeWords_canRead _ _ _ _ _ _ access.third,
      writeWords_canRead _ _ _ _ _ _ access.fourth⟩
  · intro j
    rw [destination, done.memory]
    have access := frame.outputWrite j
    exact ⟨(writeWords_canWrite _ _ _ _ _ _).trans access.first,
      (writeWords_canWrite _ _ _ _ _ _).trans access.second,
      (writeWords_canWrite _ _ _ _ _ _).trans access.third,
      (writeWords_canWrite _ _ _ _ _ _).trans access.fourth⟩
  · intro j k
    rw [destination, source]
    exact frame.separate j k
  · intro j k different
    rw [destination, destination]
    exact frame.outputSeparate j k different

private theorem remains_local {s t : State} {i : Fin 3} (frame : OutputFrame s)
    (done : CopiedOutput s t i) (j : Fin 3) :
    readLimbs t.mem (fromLocal t j).base = readLimbs s.mem (fromLocal s j).base := by
  have addr : fromLocal t j = fromLocal s j := by simp [fromLocal, done.stack]
  rw [addr, done.memory]
  have preserve := kept_limbs s.mem (toCoordinate s i) (fromLocal s j)
    (readLimbs s.mem (fromLocal s i).base) rfl (frame.outputValid i) (frame.localsValid j)
    (frame.separate i j) 0 (by change 0 + 32 ≤ 32; decide)
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using preserve

private theorem remains_output {s t : State} {i : Fin 3} (frame : OutputFrame s)
    (done : CopiedOutput s t i) (j : Fin 3) (other : i ≠ j) :
    readLimbs t.mem (toCoordinate t j).base = readLimbs s.mem (toCoordinate s j).base := by
  have addr : toCoordinate t j = toCoordinate s j := by simp [toCoordinate, done.output]
  rw [addr, done.memory]
  have preserve := kept_limbs s.mem (toCoordinate s i) (toCoordinate s j)
    (readLimbs s.mem (fromLocal s i).base) rfl (frame.outputValid i) (frame.outputValid j)
    (frame.outputSeparate i j other) 0 (by change 0 + 32 ≤ 32; decide)
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using preserve

private theorem written_out {s t : State} {i : Fin 3} (done : CopiedOutput s t i) :
    readLimbs t.mem (toCoordinate t i).base = readLimbs s.mem (fromLocal s i).base := by
  have addr : toCoordinate t i = toCoordinate s i := by simp [toCoordinate, done.output]
  rw [addr, done.memory]
  exact Crypto.P256.PointLoad.read_written_limbs _ _ _

theorem output_copy (s : State) (frame : OutputFrame s) :
    let t := runDecoded copyResult s
    (∀ i : Fin 3, readLimbs t.mem (toCoordinate t i).base = readLimbs s.mem (fromLocal s i).base) ∧
      t.pc = s.pc + 72#64 ∧ t.status = s.status ∧ t.readReg64 .x19 = s.readReg64 .x19 ∧ t.sp = s.sp := by
  let s1 := runDecoded (copyCoordinateOut 0) s
  let s2 := runDecoded (copyCoordinateOut 1) s1
  let s3 := runDecoded (copyCoordinateOut 2) s2
  have r1 : CopiedOutput s s1 0 := copy_out 0 s frame
  have f1 := frame_after_out frame r1
  have r2 : CopiedOutput s1 s2 1 := copy_out 1 s1 f1
  have f2 := frame_after_out f1 r2
  have r3 : CopiedOutput s2 s3 2 := copy_out 2 s2 f2
  have run : runDecoded copyResult s = s3 := by
    change runDecoded (copyCoordinateOut 0 ++ copyCoordinateOut 1 ++ copyCoordinateOut 2) s = _
    rw [run_append, run_append]
  rw [run]
  refine ⟨?_, ?_, r3.status.trans (r2.status.trans r1.status), r3.output.trans (r2.output.trans r1.output),
    r3.stack.trans (r2.stack.trans r1.stack)⟩
  · intro i
    have casesI : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide +kernel
    rcases casesI i with rfl | rfl | rfl
    · exact (remains_output f2 r3 0 (by decide)).trans ((remains_output f1 r2 0 (by decide)).trans (written_out r1))
    · exact (remains_output f2 r3 1 (by decide)).trans ((written_out r2).trans (remains_local frame r1 1))
    · exact (written_out r3).trans ((remains_local f1 r2 2).trans (remains_local frame r1 2))
  · rw [r3.pc, r2.pc, r1.pc]
    bv_omega

theorem output_keeps_outside (s : State) (frame : OutputFrame s) (address : BitVec 64)
    (outside : ∀ i : Fin 3, ¬(toCoordinate s i).Contains address) :
    (runDecoded copyResult s).mem.cells address = s.mem.cells address := by
  let s1 := runDecoded (copyCoordinateOut 0) s
  let s2 := runDecoded (copyCoordinateOut 1) s1
  let s3 := runDecoded (copyCoordinateOut 2) s2
  have r1 : CopiedOutput s s1 0 := copy_out 0 s frame
  have f1 := frame_after_out frame r1
  have r2 : CopiedOutput s1 s2 1 := copy_out 1 s1 f1
  have f2 := frame_after_out f1 r2
  have r3 : CopiedOutput s2 s3 2 := copy_out 2 s2 f2
  have keep {u v : State} {i : Fin 3} (effect : CopiedOutput u v i) (ready : OutputFrame u)
      (sameOutput : u.readReg64 .x19 = s.readReg64 .x19) : v.mem.cells address = u.mem.cells address := by
    have apart : ¬(toCoordinate u i).Contains address := by
      simpa only [toCoordinate, sameOutput] using outside i
    have dist := caller_outside_delta _ (ready.outputValid i) address apart
    rw [effect.memory]
    exact writeWords_outside _ _ _ 4 address dist
  change (runDecoded (copyCoordinateOut 0 ++ copyCoordinateOut 1 ++ copyCoordinateOut 2) s).mem.cells address = _
  rw [run_append, run_append]
  exact (keep r3 f2 (r2.output.trans r1.output)).trans ((keep r2 f1 r1.output).trans (keep r1 frame rfl))

private theorem frame_after_call {base : BitVec 64} {i : CallIndex} {s t : State} {words : Words}
    (frame : OutputFrame s) (done : Returned base i s t words) : OutputFrame t := by
  have destination (j : Fin 3) : toCoordinate t j = toCoordinate s j := by simp [toCoordinate, done.output]
  have source (j : Fin 3) : fromLocal t j = fromLocal s j := by simp [fromLocal, done.stack]
  constructor
  · intro j; rw [destination]; exact frame.outputValid j
  · intro j; rw [source]; exact frame.localsValid j
  · intro j
    rw [source, done.memory]
    have access := frame.localRead j
    exact ⟨writeWords_canRead _ _ _ _ _ _ access.first,
      writeWords_canRead _ _ _ _ _ _ access.second,
      writeWords_canRead _ _ _ _ _ _ access.third,
      writeWords_canRead _ _ _ _ _ _ access.fourth⟩
  · intro j
    rw [destination, done.memory]
    have access := frame.outputWrite j
    exact ⟨(writeWords_canWrite _ _ _ _ _ _).trans access.first,
      (writeWords_canWrite _ _ _ _ _ _).trans access.second,
      (writeWords_canWrite _ _ _ _ _ _).trans access.third,
      (writeWords_canWrite _ _ _ _ _ _).trans access.fourth⟩
  · intro j k; rw [destination, source]; exact frame.separate j k
  · intro j k different; rw [destination, destination]; exact frame.outputSeparate j k different

theorem frame_after_calls {base : BitVec 64} {indices : List CallIndex} {s t : State} {events}
    (frame : OutputFrame s) (run : CallSequence base indices s events t) : OutputFrame t := by
  induction run with
  | nil => exact frame
  | cons _ _ _ effect _ ih => exact ih (frame_after_call frame effect)

private theorem output_instructions :
    checkStraightLine codeImage 1048 copyResult = true := by decide +kernel

theorem output_replay {base : BitVec 64} (s : State) (frame : OutputFrame s)
    (pc : s.pc = base + 1048#64) (loaded : (imageAt base .parent).CodeLoaded s.mem)
    (active : s.status = .Running) :
    ∃ events, LinkedExecution (imageAt base) s events (runDecoded copyResult s) ∧ events.length = 18 ∧
      events = decodedEvents copyResult s := by
  have live : (runDecoded copyResult s).status = .Running := (output_copy s frame).2.2.1.trans active
  obtain ⟨events, replay⟩ := fragment_replay output_instructions pc loaded live
  refine ⟨events, replay_linked (imageAt := imageAt base) (routine := Routine.parent) replay
    (checkStraightLine_permitted output_instructions), ?_, replay.decoded_events⟩
  rw [replay.decoded_events, decodedEvents_length]
  rfl

def readResult (s : State) : Point Nat :=
  ⟨(readLimbs s.mem (toCoordinate s 0).base).value,
    (readLimbs s.mem (toCoordinate s 1).base).value,
    (readLimbs s.mem (toCoordinate s 2).base).value⟩

/-- Execute the linked arithmetic calls and the actual output stores when
    the copied input and the caller's owned frame are ready. -/
theorem execute_and_store {base : BitVec 64} (s : State) (first second : Point Montgomery)
    (pc : s.pc = base + 188#64) (work : Resources base s) (frame : OutputFrame s)
    (firstX : values s 0 = first.x.raw.val) (firstY : values s 1 = first.y.raw.val)
    (firstZ : values s 2 = first.z.raw.val) (secondX : values s 3 = second.x.raw.val)
    (secondY : values s 4 = second.y.raw.val) (secondZ : values s 5 = second.z.raw.val)
    (coefficientLoaded : values s 14 = coefficient.raw.val) :
    ∃ t events, LinkedExecution (imageAt base) s events t ∧
      t.pc = base + 1120#64 ∧ t.status = .Running ∧ t.sp = s.sp ∧
      t.readReg64 .x19 = s.readReg64 .x19 ∧ readResult t = ⟨(reference first second).x.raw.val, (reference first second).y.raw.val, (reference first second).z.raw.val⟩ := by
  obtain ⟨result, events, sequence, computation, next, resources, value, _⟩ :=
    execute_arithmetic s first second pc work firstX firstY firstZ secondX secondY secondZ coefficientLoaded
  let written := runDecoded copyResult result
  have copied := output_copy result (frame_after_calls frame sequence)
  have live : written.status = .Running := copied.2.2.1.trans resources.active
  obtain ⟨writtenEvents, replay⟩ := fragment_replay output_instructions
    (show result.pc = base + BitVec.ofNat 64 1048 from next) (resources.loaded .parent) live
  have copies := replay_linked (imageAt := imageAt base) (routine := Routine.parent) replay
    (checkStraightLine_permitted output_instructions)
  have kept := call_sequence_frame sequence
  refine ⟨written, events ++ writtenEvents, computation.append copies, ?_, live,
    copied.2.2.2.2.trans kept.1, copied.2.2.2.1.trans kept.2.1, ?_⟩
  · rw [copied.2.1, next, BitVec.add_assoc]
    rfl
  · have same (i : Fin 3) : (readLimbs written.mem (toCoordinate written i).base).value =
        (readLimbs result.mem (fromLocal result i).base).value := congrArg Words.value (copied.1 i)
    change readResult written = _
    have bridge : readResult written = finish (values result) := by
      unfold readResult
      rw [same 0, same 1, same 2]
      rfl
    exact bridge.trans value

end Crypto.P256.PointAdd.ARM64
