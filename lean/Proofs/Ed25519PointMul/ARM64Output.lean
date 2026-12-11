import Proofs.Ed25519PointMul.ARM64Start

namespace Crypto.Ed25519.PointMul.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside writeWords_byte read64_byte read64_eq_of_cells)
open Crypto.X25519.Add.ARM64 (storeWords readWords)
open Crypto.Ed25519.PointAdd.ARM64 (pointAt)
open Crypto.Ed25519.PointEncode (PointBytes)
open Crypto.Ed25519.PublicKey.ARM64 (observeDecoded snapshotEvents)

def mulDest (s : Arm64.State) (i : Nat) := s.readReg64 .x19 + BitVec.ofNat 64 (32 * i)
def mulSource (s : Arm64.State) (i : Nat) := s.sp + BitVec.ofNat 64 (32 * i)

structure MulCopyCoordinateAccess (s : Arm64.State) (i : Fin 4) : Prop where
  read : ∀ j : Fin 4, s.mem.canRead (mulSource s i.val + BitVec.ofNat 64 (8 * j.val)) 8 = true
  write : ∀ j : Fin 4, s.mem.canWrite (mulDest s i.val + BitVec.ofNat 64 (8 * j.val)) 8 = true

structure MulCopyCoordinateView (s out : Arm64.State) (i : Nat) : Prop where
  memory : out.mem = storeWords s.mem (mulDest s i) (readWords s.mem (mulSource s i))
  dest : out.readReg64 .x19 = s.readReg64 .x19
  stack : out.sp = s.sp
  pc : out.pc = s.pc + 24#64
  live : out.status = s.status

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem mulOutputCoordinate_effect (s : Arm64.State) (i : Fin 4) (ready : MulCopyCoordinateAccess s i) :
    MulCopyCoordinateView s (runDecoded (mulOutputCoordinate i.val) s) i.val := by
  have r0 := ready.read 0
  have r1 := ready.read 1
  have r2 := ready.read 2
  have r3 := ready.read 3
  have w0 := ready.write 0
  have w1 := ready.write 1
  have w2 := ready.write 2
  have w3 := ready.write 3
  have off : (BitVec.ofNat 12 (32 * i.val)).zeroExtend 64 = BitVec.ofNat 64 (32 * i.val) := by
    exact (show ∀ j : Fin 4, (BitVec.ofNat 12 (32 * j.val)).zeroExtend 64 =
      BitVec.ofNat 64 (32 * j.val) by decide +kernel) i
  simp (config := {decide := true}) [mulSource, mulDest, Arm64.State.readReg64, Arm64.RegFile.read,
    BitVec.add_assoc] at r0 r1 r2 r3 w0 w1 w2 w3
  constructor <;>
    simp (config := {decide := true}) [mulOutputCoordinate, mulSource, mulDest, readWords, storeWords,
      runDecoded, Arm64.execInstWithSvc, Arm64.execLdp, Arm64.execStp, Arm64.execAddSubImm,
      Arm64.evalAddSub, addWithCarry64_add, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
      Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.State.readReg64, Arm64.State.writeReg,
      Arm64.State.writeReg64, Arm64.State.readReg, Arm64.RegFile.read, Arm64.RegFile.write,
      Arm64.State.advancePC, Arm64.State.setMem, Arm64.Memory.readSized, Arm64.Memory.writeSized,
      off, r0, r1, r2, r3, w0, w1, w2, w3, BitVec.add_assoc, Arm64.Reg.sp, Arm64.State.spAligned]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem outputObservations (s : Arm64.State) (i : Fin 4) (ready : MulCopyCoordinateAccess s i) :
    observeDecoded (mulOutputCoordinate i.val) s = snapshotEvents s.pc s.sp (mulSource s i.val) (mulDest s i.val) := by
  have r0 := ready.read 0
  have r1 := ready.read 1
  have r2 := ready.read 2
  have r3 := ready.read 3
  have w0 := ready.write 0
  have w1 := ready.write 1
  have w2 := ready.write 2
  have w3 := ready.write 3
  have off : (BitVec.ofNat 12 (32 * i.val)).zeroExtend 64 = BitVec.ofNat 64 (32 * i.val) := by
    exact (show ∀ j : Fin 4, (BitVec.ofNat 12 (32 * j.val)).zeroExtend 64 =
      BitVec.ofNat 64 (32 * j.val) by decide +kernel) i
  simp (config := {decide := true}) [mulSource, mulDest, Arm64.State.readReg64, Arm64.RegFile.read,
    BitVec.add_assoc] at r0 r1 r2 r3 w0 w1 w2 w3
  simp (config := {decide := true}) [mulOutputCoordinate, mulSource, mulDest, observeDecoded, snapshotEvents, instructionObservation, dataAccesses,
       Arm64.execInstWithSvc, Arm64.execLdp, Arm64.execStp, Arm64.execAddSubImm,
      Arm64.evalAddSub, addWithCarry64_add, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
      Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.State.readReg64, Arm64.State.writeReg,
      Arm64.State.writeReg64, Arm64.State.readReg, Arm64.RegFile.read, Arm64.RegFile.write,
      Arm64.State.advancePC, Arm64.State.setMem, Arm64.Memory.readSized, Arm64.Memory.writeSized,
      off, r0, r1, r2, r3, w0, w1, w2, w3, BitVec.add_assoc, Arm64.Reg.sp, Arm64.State.spAligned]

structure LoopExit (base : Word) (s t : State) : Prop where
  pc : t.pc = base + 312#64
  live : t.status = .Running
  stack : t.sp = s.sp - 480#64
  pointer : t.readReg64 .x19 = s.readReg64 .x2
  workspace : RoundWorkspace base t
  outside : ∀ p, ¬(stackRegion s).Contains p → t.mem.cells p = s.mem.cells p
  saved : ∀ i : Fin 96, let p := s.sp - 96#64 + BitVec.ofNat 64 i.val
    t.mem.cells p = (Crypto.HMACSHA256.ARM64.frameMem s 96#64).cells p

set_option maxHeartbeats 1200000 in
theorem accumulate {base : Word} (c : Invocation base) :
    ∃ t events, LinkedExecution (image base) c.cpu events t ∧ events.length ≤ 52 + 3311 * 256 ∧
      LoopExit base c.cpu t ∧ Result (scalarAt c.cpu (inputScalar c.cpu).base)
        (pointAt c.cpu (inputPoint c.cpu).base) (pointAt t t.sp) c.inputValid ∧
      ∃ s tail, LoopStart base c.cpu s ∧ LoopTrace base 256 s t tail ∧
        events = startTrace c.cpu.pc c.cpu.sp (inputPoint c.cpu).base ++ tail := by
  obtain ⟨s, head, headRun, headCount, start, headTrace⟩ := startReplay c
  have zero : Prefix (scalarAt c.cpu (inputScalar c.cpu).base) (pointAt c.cpu (inputPoint c.cpu).base)
      (pointAt s s.sp) c.inputValid 0 := by
    rw [start.neutral]
    exact prefix_initial c.inputValid neutralValid neutralAffine
  obtain ⟨t, tail, tailRun, tailCount, finish, result, trace⟩ := loopReplay 256 (by decide) start.pc
    (headRun.keeps_code c.wrapper) start.live start.index start.workspace start.input
    start.scalarBytes start.point zero
  refine ⟨t, head ++ tail, headRun.append tailRun, ?_,
    ⟨finish.exit, finish.live, finish.stack.trans start.stack, finish.result.trans start.result,
      finish.workspace, ?_, ?_⟩, result, ⟨s, tail, start, trace, by rw [headTrace]⟩⟩
  · rw [List.length_append, headCount]
    omega
  · intro p outside
    exact (finish.outside p (fun h => outside (stackAtLoop c start.stack p h))).trans (start.outside p outside)
  · intro i
    exact (finish.outside _ (slotOutsideLoop c start.stack i)).trans (start.saved i)

def outputWord (s : State) (i : Nat) := s.mem.read64 (s.sp + BitVec.ofNat 64 (8 * i))
def outputMemory (s : State) (n : Nat) := writeWords s.mem (s.readReg64 .x19) (outputWord s) (4 * n)

structure OutputPrefix (initial out : State) (n : Nat) : Prop where
  pc : out.pc = initial.pc + BitVec.ofNat 64 (24 * n)
  live : out.status = initial.status
  stack : out.sp = initial.sp
  pointer : out.readReg64 .x19 = initial.readReg64 .x19
  memory : out.mem = outputMemory initial n

private theorem output_decode : ∀ i : Fin 4,
    checkStraightLine pointMulProgram (312 + 24 * i.val) (mulOutputCoordinate i.val) = true :=
  by decide +kernel

theorem outputFrame {base : Word} {s : State} (c : Invocation base) (loop : LoopExit base c.cpu s)
    (n : Nat) (bound : n ≤ 4) (p : Word) (outside : ¬(outputPoint c.cpu).Contains p) :
    (outputMemory s n).cells p = s.mem.cells p := by
  have delta := caller_outside_delta (outputPoint c.cpu) c.outputFits p outside
  unfold outputMemory
  apply writeWords_outside
  rw [loop.pointer]
  change 128 ≤ (p - c.cpu.readReg64 .x2).toNat at delta
  omega

private theorem outGrants {base : Word} {s t : State} {n : Nat} {e events}
    (c : Invocation base) (loop : LoopExit base c.cpu s)
    (entryRun : LinkedExecution (image base) c.cpu e s) (run : LinkedExecution (image base) s events t)
    (within : n < 4) (prior : OutputPrefix s t n) : MulCopyCoordinateAccess t ⟨n, within⟩ := by
  constructor
  · intro i
    unfold mulSource
    rw [prior.stack, BitVec.add_assoc, ← BitVec.ofNat_add, ← show s.sp+0#64 = s.sp from BitVec.add_zero _]
    rw [BitVec.add_assoc, BitVec.zero_add]
    let region : Region := ⟨s.sp, 128⟩
    have fit : region.Valid := by simpa using (fitsPoint loop.workspace 0 (by decide))
    have read : ∀ p, region.Contains p → s.mem.canRead p 1 = true := fun p h =>
      loop.workspace.read p (pointSlice loop.workspace 0 (by decide) (by simpa using h))
    exact keepsReadable run _ _ (caller_region_read _ region fit read _ 8
      (by change 32 * n + 8 * i.val + 8 ≤ 128; have := i.isLt; omega))
  · intro i
    unfold mulDest
    rw [prior.pointer, loop.pointer, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact keepsWritable (entryRun.append run) _ _ (caller_region_write _ _ c.outputFits c.outputWrite _ 8
      (by change 32 * n + 8 * i.val + 8 ≤ 128; have := i.isLt; omega))

private theorem outputRead {base : Word} {s t : State} {n : Nat} (c : Invocation base)
    (loop : LoopExit base c.cpu s) (prior : OutputPrefix s t n) (bound : n < 4) (j : Nat) (small : j < 4) :
    t.mem.read64 (mulSource t n + BitVec.ofNat 64 (8 * j)) = outputWord s (4 * n+j) := by
  unfold mulSource outputWord
  rw [prior.stack, BitVec.add_assoc, ← BitVec.ofNat_add, show 32 * n + 8 * j = 8*(4 * n+j) by omega]
  apply read64_eq_of_cells
  intro k
  rw [prior.memory, BitVec.add_assoc, ← BitVec.ofNat_add]
  apply outputFrame c loop n (by omega)
  intro writes
  let off := 8*(4 * n+j) + k.val
  have fit : (⟨s.sp, 128⟩ : Region).Valid := by simpa using fitsPoint loop.workspace 0 (by decide)
  have inside := caller_region_contains_offset _ fit off (by change off < 128; have := k.isLt; dsimp [off]; omega)
  have stack : (roundStack s).Contains (s.sp + BitVec.ofNat 64 off) :=
    pointSlice loop.workspace 0 (by decide) (by simpa using inside)
  exact c.outputSeparate _ ⟨stackAtLoop c loop.stack _ stack, writes⟩

private theorem outputChunk {base : Word} {s t : State} {n : Nat} (c : Invocation base)
    (loop : LoopExit base c.cpu s) (prior : OutputPrefix s t n) (bound : n < 4) :
    storeWords t.mem (mulDest t n) (readWords t.mem (mulSource t n)) =
      outputMemory s (n+1) := by
  have r0 := outputRead c loop prior bound 0 (by decide)
  have r1 := outputRead c loop prior bound 1 (by decide)
  have r2 := outputRead c loop prior bound 2 (by decide)
  have r3 := outputRead c loop prior bound 3 (by decide)
  simp only [Nat.mul_zero, Nat.add_zero, BitVec.add_zero] at r0
  change t.mem.read64 (mulSource t n + (8 : Word)) = _ at r1
  change t.mem.read64 (mulSource t n + (16 : Word)) = _ at r2
  change t.mem.read64 (mulSource t n + (24 : Word)) = _ at r3
  unfold storeWords readWords
  rw [r0, r1, r2, r3]
  unfold mulDest
  rw [prior.pointer, prior.memory]
  unfold outputMemory
  rw [show 4 * (n+1) = 4 * n+1+1+1+1 by omega]
  simp only [writeWords, ← show BitVec.ofNat 64 8 = (8 : Word) from rfl,
    ← show BitVec.ofNat 64 16 = (16 : Word) from rfl,
    ← show BitVec.ofNat 64 24 = (24 : Word) from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
  have a0 : 32 * n = 8*(4 * n) := by omega
  have a1 : 32 * n+8 = 8*(4 * n+1) := by omega
  have a2 : 32 * n+16 = 8*(4 * n+1+1) := by omega
  have a3 : 32 * n+24 = 8*(4 * n+1+1+1) := by omega
  rw [a1, a2, a3, a0]

def outputTrace (pc sp pointer : Word) : Nat → List InstructionObservation
  | 0 => []
  | n + 1 => outputTrace pc sp pointer n ++ snapshotEvents
      (pc + BitVec.ofNat 64 (24 * n)) sp
      (sp + BitVec.ofNat 64 (32 * n)) (pointer + BitVec.ofNat 64 (32 * n))

set_option maxHeartbeats 1700000 in
theorem outputReplay {base : Word} {s : State} {e}
    (c : Invocation base) (loop : LoopExit base c.cpu s) (entryRun : LinkedExecution (image base) c.cpu e s)
    (n : Nat) (bound : n ≤ 4) :
    ∃ t events, LinkedExecution (image base) s events t ∧ events.length = 6 * n ∧ OutputPrefix s t n ∧
      events = outputTrace s.pc s.sp (s.readReg64 .x19) n := by
  induction n with
  | zero => exact ⟨s, [], .nil _ loop.live, by simp, ⟨by simp, rfl, rfl, rfl, rfl⟩, rfl⟩
  | succ n ih =>
    obtain ⟨t, priorEvents, priorPath, priorCount, prior, priorTrace⟩ := ih (by omega)
    let i : Fin 4 := ⟨n, by omega⟩
    have effect := mulOutputCoordinate_effect t i (outGrants c loop entryRun priorPath (by omega) prior)
    have pc : t.pc = base + BitVec.ofNat 64 (312 + 24 * n) := by
      rw [prior.pc, loop.pc, BitVec.add_assoc, BitVec.ofNat_add]
    obtain ⟨events, step, count, stepTrace⟩ := localFragment_exact (output_decode i) pc
      (priorPath.keeps_code (entryRun.keeps_code c.wrapper)) (effect.live.trans (prior.live.trans loop.live))
    refine ⟨_, _, priorPath.append step, ?_, ⟨?_, effect.live.trans prior.live, effect.stack.trans prior.stack,
      effect.dest.trans prior.pointer, effect.memory.trans (outputChunk c loop prior (by omega))⟩, ?_⟩
    · rw [List.length_append, priorCount, count]
      change 6 * n + 6 = 6*(n+1)
      omega
    · rw [effect.pc, prior.pc, BitVec.add_assoc]
      congr 1
      rw [← show BitVec.ofNat 64 24 = 24#64 from rfl, ← BitVec.ofNat_add]
      congr 1

    · rw [outputTrace, priorTrace, stepTrace, outputObservations t i
        (outGrants c loop entryRun priorPath (by omega) prior), mulSource, mulDest,
        prior.pc, prior.stack, prior.pointer]

theorem outputBinding {s t : State} (h : OutputPrefix s t 4) :
    pointAt t (s.readReg64 .x19) = pointAt s s.sp := by
  apply Vector.ext
  intro j hj
  let word := j / 8
  let byte : Fin 8 := ⟨j % 8, Nat.mod_lt _ (by decide)⟩
  have address (p : Word) : p + BitVec.ofNat 64 (8 * word) + BitVec.ofNat 64 byte.val =
      p + BitVec.ofNat 64 j := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 1
    exact congrArg (BitVec.ofNat 64) (Nat.div_add_mod j 8)
  have stored := writeWords_byte s.mem (s.readReg64 .x19) (outputWord s) 16 word byte
    (by dsimp [word]; omega) (by decide)
  rw [address, outputWord, read64_byte, address] at stored
  simp only [pointAt, Vector.getElem_ofFn, h.memory]
  exact congrArg UInt8.ofBitVec stored

end Crypto.Ed25519.PointMul.ARM64
