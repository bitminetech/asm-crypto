import Proofs.Secp256k1PointAdd.ARMCopy
import Proofs.Secp256k1PointAdd.ARMFieldCalls
import Proofs.P256PointLoad.WordMemory

namespace Crypto.Secp256k1.PointAdd.ARM64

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

def initialCoordinate (s : State) (i : Fin 6) : Region :=
  ⟨s.readReg64 (if i.val < 3 then .x0 else .x1) + BitVec.ofNat 64 (32 * (i.val % 3)), 32⟩

def initialLocal (s : State) (i : Fin 6) : Region :=
  ⟨s.sp + BitVec.ofNat 64 (32 * i.val), 32⟩

structure InputFrame (s : State) : Prop where
  inputValid : ∀ i : Fin 6, (initialCoordinate s i).Valid
  localValid : ∀ i : Fin 6, (initialLocal s i).Valid
  inputRead : ∀ i : Fin 6, ReadBlock s.mem (initialCoordinate s i).base
  localWrite : ∀ i : Fin 6, WriteBlock s.mem (initialLocal s i).base
  separate : ∀ i j : Fin 6, (initialLocal s i).Disjoint (initialCoordinate s j)
  localSeparate : ∀ i j : Fin 6, i ≠ j → (initialLocal s i).Disjoint (initialLocal s j)

def inputDirection (i : Fin 6) : CopyDirection := if i.val < 3 then .first else .second

def inputOffset (i : Fin 6) : BitVec 12 := BitVec.ofNat 12 (32 * (i.val % 3))
def localOffset (i : Fin 6) : BitVec 12 := BitVec.ofNat 12 (32 * i.val)

def copyCoordinateIn (i : Fin 6) : List Arm64.Instr :=
  copyAt (inputDirection i) (localOffset i) (inputOffset i)

private theorem input_offset (i : Fin 6) :
    (inputOffset i).zeroExtend 64 = BitVec.ofNat 64 (32 * (i.val % 3)) := by
  exact (by decide +kernel : ∀ j : Fin 6, (inputOffset j).zeroExtend 64 = BitVec.ofNat 64 (32 * (j.val % 3))) i

private theorem local_offset (i : Fin 6) :
    (localOffset i).zeroExtend 64 = BitVec.ofNat 64 (32 * i.val) := by
  exact (by decide +kernel : ∀ j : Fin 6, (localOffset j).zeroExtend 64 = BitVec.ofNat 64 (32 * j.val)) i

structure CopiedInput (s t : State) (i : Fin 6) : Prop where
  memory : t.mem = writeLimbs s.mem (initialLocal s i).base (readLimbs s.mem (initialCoordinate s i).base)
  input : t.readReg64 .x0 = s.readReg64 .x0
  second : t.readReg64 .x1 = s.readReg64 .x1
  output : t.readReg64 .x19 = s.readReg64 .x19
  modulus : t.readReg64 .x28 = s.readReg64 .x28
  coefficient : t.readReg64 .x27 = s.readReg64 .x27
  stack : t.sp = s.sp
  pc : t.pc = s.pc + 24#64
  status : t.status = s.status

theorem copy_in (i : Fin 6) (s : State) (frame : InputFrame s) :
    CopiedInput s (runDecoded (copyCoordinateIn i) s) i := by
  have src : sourceAt s (inputDirection i) (inputOffset i) = (initialCoordinate s i).base := by
    by_cases first : i.val < 3 <;> simp [sourceAt, inputDirection, initialCoordinate, input_offset i, first]
  have dst : targetAt s (inputDirection i) (localOffset i) = (initialLocal s i).base := by
    by_cases first : i.val < 3 <;> simp [targetAt, inputDirection, initialLocal, local_offset i, first]
  have done := copied s (inputDirection i) (localOffset i) (inputOffset i)
    (src ▸ frame.inputRead i) (dst ▸ frame.localWrite i)
  exact ⟨by simpa only [src, dst] using done.memory, done.sourceAddress, done.secondAddress, done.outputAddress,
    done.modulusAddress, done.coefficientAddress, done.stack, done.pc, done.live⟩

private theorem input_base_after_copy {s t : State} {i : Fin 6} (done : CopiedInput s t i) (j : Fin 6) :
    initialCoordinate t j = initialCoordinate s j := by
  by_cases first : j.val < 3 <;> simp [initialCoordinate, first, done.input, done.second]

private theorem input_after_copy {s t : State} {i : Fin 6} (frame : InputFrame s) (done : CopiedInput s t i) :
    InputFrame t := by
  have destination (j : Fin 6) : initialLocal t j = initialLocal s j := by simp [initialLocal, done.stack]
  have source (j : Fin 6) : initialCoordinate t j = initialCoordinate s j := input_base_after_copy done j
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

private theorem remains_input {s t : State} {i : Fin 6} (frame : InputFrame s)
    (done : CopiedInput s t i) (j : Fin 6) :
    readLimbs t.mem (initialCoordinate t j).base = readLimbs s.mem (initialCoordinate s j).base := by
  have addr : initialCoordinate t j = initialCoordinate s j := input_base_after_copy done j
  rw [addr, done.memory]
  have preserve := kept_limbs s.mem (initialLocal s i) (initialCoordinate s j)
    (readLimbs s.mem (initialCoordinate s i).base) rfl (frame.localValid i) (frame.inputValid j)
    (frame.separate i j) 0 (by change 0 + 32 ≤ 32; decide)
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using preserve

private theorem remains_local {s t : State} {i : Fin 6} (frame : InputFrame s)
    (done : CopiedInput s t i) (j : Fin 6) (other : i ≠ j) :
    readLimbs t.mem (initialLocal t j).base = readLimbs s.mem (initialLocal s j).base := by
  have addr : initialLocal t j = initialLocal s j := by simp [initialLocal, done.stack]
  rw [addr, done.memory]
  have preserve := kept_limbs s.mem (initialLocal s i) (initialLocal s j)
    (readLimbs s.mem (initialCoordinate s i).base) rfl (frame.localValid i) (frame.localValid j)
    (frame.localSeparate i j other) 0 (by change 0 + 32 ≤ 32; decide)
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using preserve

private theorem written_in {s t : State} {i : Fin 6} (done : CopiedInput s t i) :
    readLimbs t.mem (initialLocal t i).base = readLimbs s.mem (initialCoordinate s i).base := by
  have addr : initialLocal t i = initialLocal s i := by simp [initialLocal, done.stack]
  rw [addr, done.memory]
  exact read_written_limbs _ _ _

structure InputCopied (s t : State) : Prop where
  values : ∀ i : Fin 6, readLimbs t.mem (initialLocal t i).base = readLimbs s.mem (initialCoordinate s i).base
  pc : t.pc = s.pc + 144#64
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
  let s4 := runDecoded (copyCoordinateIn 3) s3
  let s5 := runDecoded (copyCoordinateIn 4) s4
  let s6 := runDecoded (copyCoordinateIn 5) s5
  have r1 : CopiedInput s s1 0 := copy_in 0 s frame
  have f1 := input_after_copy frame r1
  have r2 : CopiedInput s1 s2 1 := copy_in 1 s1 f1
  have f2 := input_after_copy f1 r2
  have r3 : CopiedInput s2 s3 2 := copy_in 2 s2 f2
  have f3 := input_after_copy f2 r3
  have r4 : CopiedInput s3 s4 3 := copy_in 3 s3 f3
  have f4 := input_after_copy f3 r4
  have r5 : CopiedInput s4 s5 4 := copy_in 4 s4 f4
  have f5 := input_after_copy f4 r5
  have r6 : CopiedInput s5 s6 5 := copy_in 5 s5 f5
  have run : runDecoded copyInput s = s6 := by
    change runDecoded (copyCoordinateIn 0 ++ copyCoordinateIn 1 ++ copyCoordinateIn 2 ++ copyCoordinateIn 3 ++ copyCoordinateIn 4 ++ copyCoordinateIn 5) s = _
    rw [run_append, run_append, run_append, run_append, run_append]
  rw [run]
  refine ⟨?_, ?_, (r6.stack).trans ((r5.stack).trans ((r4.stack).trans ((r3.stack).trans ((r2.stack).trans (r1.stack))))),
    (r6.output).trans ((r5.output).trans ((r4.output).trans ((r3.output).trans ((r2.output).trans (r1.output))))),
    (r6.modulus).trans ((r5.modulus).trans ((r4.modulus).trans ((r3.modulus).trans ((r2.modulus).trans (r1.modulus))))),
    (r6.coefficient).trans ((r5.coefficient).trans ((r4.coefficient).trans ((r3.coefficient).trans ((r2.coefficient).trans (r1.coefficient))))),
    (r6.status).trans ((r5.status).trans ((r4.status).trans ((r3.status).trans ((r2.status).trans (r1.status)))))⟩
  · intro i
    have casesI : ∀ j : Fin 6, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by
      decide +kernel
    rcases casesI i with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (remains_local f5 r6 0 (by decide)).trans ((remains_local f4 r5 0 (by decide)).trans ((remains_local f3 r4 0 (by decide)).trans ((remains_local f2 r3 0 (by decide)).trans ((remains_local f1 r2 0 (by decide)).trans (written_in r1)))))
    · exact (remains_local f5 r6 1 (by decide)).trans ((remains_local f4 r5 1 (by decide)).trans ((remains_local f3 r4 1 (by decide)).trans ((remains_local f2 r3 1 (by decide)).trans ((written_in r2).trans (remains_input frame r1 1)))))
    · exact (remains_local f5 r6 2 (by decide)).trans ((remains_local f4 r5 2 (by decide)).trans ((remains_local f3 r4 2 (by decide)).trans ((written_in r3).trans ((remains_input f1 r2 2).trans (remains_input frame r1 2)))))
    · exact (remains_local f5 r6 3 (by decide)).trans ((remains_local f4 r5 3 (by decide)).trans ((written_in r4).trans ((remains_input f2 r3 3).trans ((remains_input f1 r2 3).trans (remains_input frame r1 3)))))
    · exact (remains_local f5 r6 4 (by decide)).trans ((written_in r5).trans ((remains_input f3 r4 4).trans ((remains_input f2 r3 4).trans ((remains_input f1 r2 4).trans (remains_input frame r1 4)))))
    · exact (written_in r6).trans ((remains_input f4 r5 5).trans ((remains_input f3 r4 5).trans ((remains_input f2 r3 5).trans ((remains_input f1 r2 5).trans (remains_input frame r1 5)))))
  · rw [r6.pc, r5.pc, r4.pc, r3.pc, r2.pc, r1.pc]
    bv_omega

theorem input_keeps_outside (s : State) (frame : InputFrame s) (address : BitVec 64)
    (outside : ∀ i : Fin 6, ¬(initialLocal s i).Contains address) :
    (runDecoded copyInput s).mem.cells address = s.mem.cells address := by
  let s1 := runDecoded (copyCoordinateIn 0) s
  let s2 := runDecoded (copyCoordinateIn 1) s1
  let s3 := runDecoded (copyCoordinateIn 2) s2
  let s4 := runDecoded (copyCoordinateIn 3) s3
  let s5 := runDecoded (copyCoordinateIn 4) s4
  let s6 := runDecoded (copyCoordinateIn 5) s5
  have r1 : CopiedInput s s1 0 := copy_in 0 s frame
  have f1 := input_after_copy frame r1
  have r2 : CopiedInput s1 s2 1 := copy_in 1 s1 f1
  have f2 := input_after_copy f1 r2
  have r3 : CopiedInput s2 s3 2 := copy_in 2 s2 f2
  have f3 := input_after_copy f2 r3
  have r4 : CopiedInput s3 s4 3 := copy_in 3 s3 f3
  have f4 := input_after_copy f3 r4
  have r5 : CopiedInput s4 s5 4 := copy_in 4 s4 f4
  have f5 := input_after_copy f4 r5
  have r6 : CopiedInput s5 s6 5 := copy_in 5 s5 f5
  have keep {u v : State} {i : Fin 6} (effect : CopiedInput u v i) (ready : InputFrame u)
      (sameStack : u.sp = s.sp) : v.mem.cells address = u.mem.cells address := by
    have apart : ¬(initialLocal u i).Contains address := by
      simpa only [initialLocal, sameStack] using outside i
    have dist := caller_outside_delta _ (ready.localValid i) address apart
    rw [effect.memory]
    exact writeWords_outside _ _ _ 4 address dist
  change (runDecoded (copyCoordinateIn 0 ++ copyCoordinateIn 1 ++ copyCoordinateIn 2 ++ copyCoordinateIn 3 ++ copyCoordinateIn 4 ++ copyCoordinateIn 5) s).mem.cells address = _
  rw [run_append, run_append, run_append, run_append, run_append]
  exact (keep r6 f5 ((r5.stack).trans ((r4.stack).trans ((r3.stack).trans ((r2.stack).trans (r1.stack)))))).trans ((keep r5 f4 ((r4.stack).trans ((r3.stack).trans ((r2.stack).trans (r1.stack))))).trans ((keep r4 f3 ((r3.stack).trans ((r2.stack).trans (r1.stack)))).trans ((keep r3 f2 ((r2.stack).trans (r1.stack))).trans ((keep r2 f1 (r1.stack)).trans (keep r1 frame rfl)))))

private theorem input_instructions : checkStraightLine codeImage 44 copyInput = true := by
  decide +kernel

theorem input_replay {base : BitVec 64} (s : State) (frame : InputFrame s)
    (pc : s.pc = base + 44#64) (loaded : (imageAt base .parent).CodeLoaded s.mem) (live : s.status = .Running) :
    ∃ events, LinkedExecution (imageAt base) s events (runDecoded copyInput s) ∧
      InputCopied s (runDecoded copyInput s) ∧ events.length = 36 ∧ events = decodedEvents copyInput s := by
  have copied := read_input s frame
  obtain ⟨events, path⟩ := fragment_replay input_instructions pc loaded (copied.status.trans live)
  refine ⟨events, replay_linked (imageAt := imageAt base) (routine := Routine.parent) path
    (checkStraightLine_permitted input_instructions), copied, ?_, path.decoded_events⟩
  rw [path.decoded_events, decodedEvents_length]
  rfl

end Crypto.Secp256k1.PointAdd.ARM64
