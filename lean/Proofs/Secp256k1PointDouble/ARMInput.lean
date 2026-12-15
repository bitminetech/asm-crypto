import Proofs.Secp256k1PointDouble.ARMCopy
import Proofs.Secp256k1PointDouble.ARMSavedFrame
import Proofs.P256PointLoad.WordMemory

namespace Crypto.Secp256k1.PointDouble.ARM64

open Arm64 (State Memory)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (runDecoded caller_outside_delta)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs ReadBlock WriteBlock)
open Crypto.P256.PointLoad (kept_limbs read_written_limbs)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_canWrite writeWords_outside decodedEvents decodedEvents_length)
open Crypto.Poly1305.ARM64 (run_append checkStraightLine checkStraightLine_permitted fragment_replay)

set_option maxRecDepth 17000
set_option maxHeartbeats 8500000

def initialCoordinate (s : State) (i : Fin 3) : Region :=
  ⟨s.readReg64 .x0 + BitVec.ofNat 64 (32 * i.val), 32⟩

def initialLocal (s : State) (i : Fin 3) : Region :=
  ⟨s.sp + BitVec.ofNat 64 (32 * i.val), 32⟩

structure InputFrame (s : State) : Prop where
  inputValid : ∀ i : Fin 3, (initialCoordinate s i).Valid
  localValid : ∀ i : Fin 3, (initialLocal s i).Valid
  inputRead : ∀ i : Fin 3, ReadBlock s.mem (initialCoordinate s i).base
  localWrite : ∀ i : Fin 3, WriteBlock s.mem (initialLocal s i).base
  separate : ∀ i j : Fin 3, (initialLocal s i).Disjoint (initialCoordinate s j)
  localSeparate : ∀ i j : Fin 3, i ≠ j → (initialLocal s i).Disjoint (initialLocal s j)

def copyCoordinateIn (i : Fin 3) : List Arm64.Instr :=
  let off := BitVec.ofNat 12 (32 * i.val)
  copyAt .input off off

private theorem input_offset (i : Fin 3) :
    (BitVec.ofNat 12 (32 * i.val)).zeroExtend 64 = BitVec.ofNat 64 (32 * i.val) := by
  have all : ∀ j : Fin 3, (BitVec.ofNat 12 (32 * j.val)).zeroExtend 64 = BitVec.ofNat 64 (32 * j.val) := by
    decide +kernel
  exact all i

structure CopiedInput (s t : State) (i : Fin 3) : Prop where
  memory : t.mem = writeLimbs s.mem (initialLocal s i).base (readLimbs s.mem (initialCoordinate s i).base)
  input : t.readReg64 .x0 = s.readReg64 .x0
  output : t.readReg64 .x19 = s.readReg64 .x19
  modulus : t.readReg64 .x28 = s.readReg64 .x28
  coefficient : t.readReg64 .x27 = s.readReg64 .x27
  stack : t.sp = s.sp
  pc : t.pc = s.pc + 24#64
  status : t.status = s.status

theorem copy_in (i : Fin 3) (s : State) (frame : InputFrame s) :
    CopiedInput s (runDecoded (copyCoordinateIn i) s) i := by
  have src : sourceAt s .input (BitVec.ofNat 12 (32 * i.val)) = (initialCoordinate s i).base := by
    simp [sourceAt, initialCoordinate, input_offset i]
  have dst : targetAt s .input (BitVec.ofNat 12 (32 * i.val)) = (initialLocal s i).base := by
    simp [targetAt, initialLocal, input_offset i]
  have done := copied s .input (BitVec.ofNat 12 (32 * i.val)) (BitVec.ofNat 12 (32 * i.val))
    (src ▸ frame.inputRead i) (dst ▸ frame.localWrite i)
  exact ⟨by simpa only [src, dst] using done.memory, done.sourceAddress, done.outputAddress,
    done.modulusAddress, done.coefficientAddress, done.stack, done.pc, done.live⟩

private theorem input_after_copy {s t : State} {i : Fin 3} (frame : InputFrame s) (done : CopiedInput s t i) :
    InputFrame t := by
  have destination (j : Fin 3) : initialLocal t j = initialLocal s j := by simp [initialLocal, done.stack]
  have source (j : Fin 3) : initialCoordinate t j = initialCoordinate s j := by simp [initialCoordinate, done.input]
  constructor
  · intro j; rw [source]; exact frame.inputValid j
  · intro j; rw [destination]; exact frame.localValid j
  · intro j
    rw [source, done.memory]
    have access := frame.inputRead j
    exact ⟨writeWords_canRead _ _ _ _ _ _ access.first, writeWords_canRead _ _ _ _ _ _ access.second,
      writeWords_canRead _ _ _ _ _ _ access.third, writeWords_canRead _ _ _ _ _ _ access.fourth⟩
  · intro j
    rw [destination, done.memory]
    have access := frame.localWrite j
    exact ⟨(writeWords_canWrite _ _ _ _ _ _).trans access.first,
      (writeWords_canWrite _ _ _ _ _ _).trans access.second,
      (writeWords_canWrite _ _ _ _ _ _).trans access.third,
      (writeWords_canWrite _ _ _ _ _ _).trans access.fourth⟩
  · intro j k; rw [destination, source]; exact frame.separate j k
  · intro j k different; rw [destination, destination]; exact frame.localSeparate j k different

private theorem remains_input {s t : State} {i : Fin 3} (frame : InputFrame s)
    (done : CopiedInput s t i) (j : Fin 3) :
    readLimbs t.mem (initialCoordinate t j).base = readLimbs s.mem (initialCoordinate s j).base := by
  have addr : initialCoordinate t j = initialCoordinate s j := by simp [initialCoordinate, done.input]
  rw [addr, done.memory]
  have preserve := kept_limbs s.mem (initialLocal s i) (initialCoordinate s j)
    (readLimbs s.mem (initialCoordinate s i).base) rfl (frame.localValid i) (frame.inputValid j)
    (frame.separate i j) 0 (by change 0 + 32 ≤ 32; decide)
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using preserve

private theorem remains_local {s t : State} {i : Fin 3} (frame : InputFrame s)
    (done : CopiedInput s t i) (j : Fin 3) (other : i ≠ j) :
    readLimbs t.mem (initialLocal t j).base = readLimbs s.mem (initialLocal s j).base := by
  have addr : initialLocal t j = initialLocal s j := by simp [initialLocal, done.stack]
  rw [addr, done.memory]
  have preserve := kept_limbs s.mem (initialLocal s i) (initialLocal s j)
    (readLimbs s.mem (initialCoordinate s i).base) rfl (frame.localValid i) (frame.localValid j)
    (frame.localSeparate i j other) 0 (by change 0 + 32 ≤ 32; decide)
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using preserve

private theorem written_in {s t : State} {i : Fin 3} (done : CopiedInput s t i) :
    readLimbs t.mem (initialLocal t i).base = readLimbs s.mem (initialCoordinate s i).base := by
  have addr : initialLocal t i = initialLocal s i := by simp [initialLocal, done.stack]
  rw [addr, done.memory]
  exact read_written_limbs _ _ _

structure InputCopied (s t : State) : Prop where
  values : ∀ i : Fin 3, readLimbs t.mem (initialLocal t i).base = readLimbs s.mem (initialCoordinate s i).base
  pc : t.pc = s.pc + 72#64
  stack : t.sp = s.sp
  output : t.readReg64 .x19 = s.readReg64 .x19
  modulus : t.readReg64 .x28 = s.readReg64 .x28
  coefficient : t.readReg64 .x27 = s.readReg64 .x27
  status : t.status = s.status

theorem read_input (s : State) (frame : InputFrame s) :
    InputCopied s (runDecoded copyInput s) := by
  let s1 := runDecoded (copyCoordinateIn 0) s
  let s2 := runDecoded (copyCoordinateIn 1) s1
  let s3 := runDecoded (copyCoordinateIn 2) s2
  have r1 : CopiedInput s s1 0 := copy_in 0 s frame
  have f1 := input_after_copy frame r1
  have r2 : CopiedInput s1 s2 1 := copy_in 1 s1 f1
  have f2 := input_after_copy f1 r2
  have r3 : CopiedInput s2 s3 2 := copy_in 2 s2 f2
  have run : runDecoded copyInput s = s3 := by
    change runDecoded (copyCoordinateIn 0 ++ copyCoordinateIn 1 ++ copyCoordinateIn 2) s = _
    rw [run_append, run_append]
  rw [run]
  refine ⟨?_, ?_, r3.stack.trans (r2.stack.trans r1.stack), r3.output.trans (r2.output.trans r1.output),
    r3.modulus.trans (r2.modulus.trans r1.modulus), r3.coefficient.trans (r2.coefficient.trans r1.coefficient),
    r3.status.trans (r2.status.trans r1.status)⟩
  · intro i
    have casesI : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide +kernel
    rcases casesI i with rfl | rfl | rfl
    · exact (remains_local f2 r3 0 (by decide)).trans ((remains_local f1 r2 0 (by decide)).trans (written_in r1))
    · exact (remains_local f2 r3 1 (by decide)).trans ((written_in r2).trans (remains_input frame r1 1))
    · exact (written_in r3).trans ((remains_input f1 r2 2).trans (remains_input frame r1 2))
  · rw [r3.pc, r2.pc, r1.pc]
    bv_omega

theorem input_keeps_outside (s : State) (frame : InputFrame s) (address : BitVec 64)
    (outside : ∀ i : Fin 3, ¬(initialLocal s i).Contains address) :
    (runDecoded copyInput s).mem.cells address = s.mem.cells address := by
  let s1 := runDecoded (copyCoordinateIn 0) s
  let s2 := runDecoded (copyCoordinateIn 1) s1
  let s3 := runDecoded (copyCoordinateIn 2) s2
  have r1 : CopiedInput s s1 0 := copy_in 0 s frame
  have f1 := input_after_copy frame r1
  have r2 : CopiedInput s1 s2 1 := copy_in 1 s1 f1
  have f2 := input_after_copy f1 r2
  have r3 : CopiedInput s2 s3 2 := copy_in 2 s2 f2
  have keep {u v : State} {i : Fin 3} (effect : CopiedInput u v i) (ready : InputFrame u)
      (sameStack : u.sp = s.sp) : v.mem.cells address = u.mem.cells address := by
    have apart : ¬(initialLocal u i).Contains address := by
      simpa only [initialLocal, sameStack] using outside i
    have dist := caller_outside_delta _ (ready.localValid i) address apart
    rw [effect.memory]
    exact writeWords_outside _ _ _ 4 address dist
  change (runDecoded (copyCoordinateIn 0 ++ copyCoordinateIn 1 ++ copyCoordinateIn 2) s).mem.cells address = _
  rw [run_append, run_append]
  exact (keep r3 f2 (r2.stack.trans r1.stack)).trans ((keep r2 f1 r1.stack).trans (keep r1 frame rfl))

private theorem input_instructions : checkStraightLine codeImage 44 copyInput = true := by
  decide +kernel

theorem input_replay {base : BitVec 64} (s : State) (frame : InputFrame s)
    (pc : s.pc = base + 44#64) (loaded : (imageAt base .parent).CodeLoaded s.mem) (live : s.status = .Running) :
    ∃ events, LinkedExecution (imageAt base) s events (runDecoded copyInput s) ∧
      InputCopied s (runDecoded copyInput s) ∧ events.length = 18 ∧ events = decodedEvents copyInput s := by
  have copied := read_input s frame
  obtain ⟨events, path⟩ := fragment_replay input_instructions pc loaded (copied.status.trans live)
  refine ⟨events, replay_linked (imageAt := imageAt base) (routine := Routine.parent) path
    (checkStraightLine_permitted input_instructions), copied, ?_, path.decoded_events⟩
  rw [path.decoded_events, decodedEvents_length]
  rfl

end Crypto.Secp256k1.PointDouble.ARM64
