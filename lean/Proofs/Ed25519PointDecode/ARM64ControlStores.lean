import Proofs.Ed25519PointDecode.ARM64Control
import Proofs.Ed25519PointDecode.ARM64RangeFromEntry

namespace Crypto.Ed25519.PointDecode.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add canWrite_write64)
open Crypto.HMACSHA256.ARM64
  (writeWords writeWords_canRead writeWords_canWrite writeWords_outside)
open Crypto.Poly1305.ARM64 (run_append callerLeave releaseLocals leave_caller)
open Crypto.ARM64.Imported (caller_outside_delta)

def fieldWritable (m : Memory) (base : BitVec 64) : Prop :=
  ∀ i : Fin 4, m.canWrite (base + BitVec.ofNat 64 (8 * i.val)) 8 = true

def constantWords (value i : Nat) : BitVec 64 :=
  if i = 0 then BitVec.ofNat 64 value else 0#64

def initializedMemory (s : State) : Memory :=
  writeWords (writeWords s.mem (s.sp + 288#64) (constantWords 0) 4)
    (s.sp + 320#64) (constantWords 1) 4

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem initializeConstants_effect (s : State) (zeroWrite : fieldWritable s.mem (s.sp + 288#64))
    (oneWrite : fieldWritable s.mem (s.sp + 320#64)) :
    let t := runDecoded initializeConstants s
    t.pc = s.pc + 36#64 ∧ t.mem = initializedMemory s ∧ t.sp = s.sp ∧
    t.status = s.status ∧ t.readReg64 .x19 = s.readReg64 .x19 ∧ t.readReg64 .x20 = s.readReg64 .x20 := by
  have z0 := zeroWrite 0
  have z1 := zeroWrite 1
  have z2 := zeroWrite 2
  have z3 := zeroWrite 3
  have o0 := oneWrite 0
  have o1 := oneWrite 1
  have o2 := oneWrite 2
  have o3 := oneWrite 3
  change s.mem.canWrite (s.sp + 288#64 + 0#64) 8 = true at z0
  change s.mem.canWrite (s.sp + 288#64 + 8#64) 8 = true at z1
  change s.mem.canWrite (s.sp + 288#64 + 16#64) 8 = true at z2
  change s.mem.canWrite (s.sp + 288#64 + 24#64) 8 = true at z3
  change s.mem.canWrite (s.sp + 320#64 + 0#64) 8 = true at o0
  change s.mem.canWrite (s.sp + 320#64 + 8#64) 8 = true at o1
  change s.mem.canWrite (s.sp + 320#64 + 16#64) 8 = true at o2
  change s.mem.canWrite (s.sp + 320#64 + 24#64) 8 = true at o3
  simp (config := {decide := true}) only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at z0 z1 z2 z3 o0 o1 o2 o3
  simp (config := {decide := true}) [initializeConstants, initializeField, initializedMemory,
    constantWords, writeWords, runDecoded, execInstWithSvc, execAddSubImm, execMoveWide, execStp,
    evalAddSub, addWithCarry64_add, MemWidth.bytes, Memory.writeSized, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, State.setMem, State.readReg, State.writeReg,
    State.readReg64, State.writeReg64, State.advancePC, RegFile.read, RegFile.write, Reg.x9,
    Reg.x13, Reg.x15, Reg.x19, Reg.x20, BitVec.add_assoc, canWrite_write64, z0, z1, z2, z3, o0, o1, o2, o3]

theorem success_effect (s : State) :
    let t := runDecoded success s
    t.pc = s.pc + 12#64 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
    t.status = s.status ∧ t.readReg64 .x0 = 0#64 := by
  simp (config := {decide := true}) [success, runDecoded, execInstWithSvc, execMoveWide,
    State.setPC, State.advancePC, State.readReg64, State.writeReg64, State.readReg, State.writeReg,
    RegFile.read, RegFile.write, Reg.x0, BitVec.add_assoc]


def wordsAt (m : Arm64.Memory) (base : BitVec 64) (i : Nat) : BitVec 64 :=
  m.read64 (base + BitVec.ofNat 64 (8 * i))

def copyMemory (m : Arm64.Memory) (source destination : BitVec 64) : Arm64.Memory :=
  writeWords m destination (wordsAt m source) 4

def fieldReadableAt (m : Arm64.Memory) (base : BitVec 64) : Prop :=
  ∀ i : Fin 4, m.canRead (base + BitVec.ofNat 64 (8 * i.val)) 8 = true

private theorem offsetExtend (n : Nat) (fit : n < 4096) :
    (BitVec.ofNat 12 n).zeroExtend 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt fit]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem copyCoordinate_effect (s : State) (source destination : Nat)
    (sourceFit : source < 4096) (destinationFit : destination < 4096)
    (readable : fieldReadableAt s.mem (s.readReg64 .x15 + BitVec.ofNat 64 source))
    (writable : fieldWritable s.mem (s.readReg64 .x19 + BitVec.ofNat 64 destination)) :
    let t := runDecoded (copyCoordinate source destination) s
    t.pc = s.pc + 24#64 ∧
    t.mem = copyMemory s.mem (s.readReg64 .x15 + BitVec.ofNat 64 source)
      (s.readReg64 .x19 + BitVec.ofNat 64 destination) ∧
    t.sp = s.sp ∧ t.status = s.status ∧ t.readReg64 .x15 = s.readReg64 .x15 ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧ t.readReg64 .x20 = s.readReg64 .x20 := by
  let a := s.readReg64 .x15 + BitVec.ofNat 64 source
  let b := s.readReg64 .x19 + BitVec.ofNat 64 destination
  have r0 : s.mem.canRead a 8 = true := by simpa [a] using readable 0
  have r1 : s.mem.canRead (a + 8#64) 8 = true := readable 1
  have r2 : s.mem.canRead (a + 16#64) 8 = true := readable 2
  have r3 : s.mem.canRead (a + 24#64) 8 = true := readable 3
  have w0 : s.mem.canWrite b 8 = true := by simpa [b] using writable 0
  have w1 : s.mem.canWrite (b + 8#64) 8 = true := writable 1
  have w2 : s.mem.canWrite (b + 16#64) 8 = true := writable 2
  have w3 : s.mem.canWrite (b + 24#64) 8 = true := writable 3
  simp (config := {decide := true}) [a, b, State.readReg64, State.readReg, RegFile.read, Reg.x15, Reg.x19,
    BitVec.add_assoc] at r0 r1 r2 r3 w0 w1 w2 w3
  simp (config := {decide := true}) [copyCoordinate, copyMemory, wordsAt, writeWords, runDecoded,
    execInstWithSvc, execAddSubImm, execLdp, execStp, evalAddSub, addWithCarry64_add,
    offsetExtend source sourceFit, offsetExtend destination destinationFit, MemWidth.bytes,
    Memory.readSized, Memory.writeSized, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    evalAddrMode, State.setMem, State.readReg, State.writeReg, State.readReg64, State.writeReg64,
    State.advancePC, RegFile.read, RegFile.write, Reg.x9, Reg.x10, Reg.x11, Reg.x12, Reg.x13, Reg.x14,
    Reg.x15, Reg.x19, Reg.x20, BitVec.add_assoc, canWrite_write64, r0, r1, r2, r3, w0, w1, w2, w3]

def writeOneCoordinate : List Instr :=
  [.addSubImm .W64 .ADD .x13 .x19 64 false,
   .moveWide .W64 .MOVZ .x9 1 0,
   .stp .W64 .x9 .xzr (.Offset .x13 0),
   .stp .W64 .xzr .xzr (.Offset .x13 16)]

theorem writeOneCoordinate_effect (s : State)
    (writable : fieldWritable s.mem (s.readReg64 .x19 + 64#64)) :
    let t := runDecoded writeOneCoordinate s
    t.pc = s.pc + 16#64 ∧
    t.mem = writeWords s.mem (s.readReg64 .x19 + 64#64) (constantWords 1) 4 ∧
    t.sp = s.sp ∧ t.status = s.status ∧ t.readReg64 .x19 = s.readReg64 .x19 := by
  let p := s.readReg64 .x19 + 64#64
  have w0 : s.mem.canWrite p 8 = true := by simpa [p] using writable 0
  have w1 : s.mem.canWrite (p + 8#64) 8 = true := writable 1
  have w2 : s.mem.canWrite (p + 16#64) 8 = true := writable 2
  have w3 : s.mem.canWrite (p + 24#64) 8 = true := writable 3
  simp (config := {decide := true}) [p, State.readReg64, State.readReg, RegFile.read, Reg.x19, BitVec.add_assoc]
    at w0 w1 w2 w3
  simp (config := {decide := true}) [writeOneCoordinate, writeWords, constantWords, runDecoded,
    execInstWithSvc, execAddSubImm, execMoveWide, execStp, evalAddSub, addWithCarry64_add,
    MemWidth.bytes, Memory.writeSized, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    evalAddrMode, State.setMem, State.readReg, State.writeReg, State.readReg64, State.writeReg64,
    State.advancePC, RegFile.read, RegFile.write, Reg.x9, Reg.x13, Reg.x19, BitVec.add_assoc,
    canWrite_write64, w0, w1, w2, w3]



def outputMemory (s : State) : Arm64.Memory :=
  let dst := s.readReg64 .x19
  let x := copyMemory s.mem (s.sp + 96#64) dst
  let y := copyMemory x s.sp (dst + 32#64)
  writeWords y (dst + 64#64) (constantWords 1) 4

def outputWritable (s : State) : Prop :=
  ∀ i : Fin 3, fieldWritable s.mem (s.readReg64 .x19 + BitVec.ofNat 64 (32 * i.val))

theorem outputCoordinates_effect (s : State) (xRead : fieldReadable s 96)
    (yRead : fieldReadable s 0) (writes : outputWritable s) :
    let t := runDecoded outputCoordinates s
    t.pc = s.pc + 68#64 ∧ t.mem = outputMemory s ∧ t.sp = s.sp ∧
    t.status = s.status ∧ t.readReg64 .x19 = s.readReg64 .x19 := by
  let setLocal : Instr := .addSubImm .W64 .ADD .x15 .sp 0 false
  let a := runDecoded [setLocal] s
  have shape : outputCoordinates =
      [setLocal] ++ copyCoordinate 96 0 ++ copyCoordinate 0 32 ++ writeOneCoordinate := by rfl
  have aEffect : a.pc = s.pc + 4#64 ∧ a.mem = s.mem ∧ a.sp = s.sp ∧ a.status = s.status ∧
      a.readReg64 .x15 = s.sp ∧ a.readReg64 .x19 = s.readReg64 .x19 := by
    simp (config := {decide := true}) [a, setLocal, runDecoded, execInstWithSvc, execAddSubImm,
      evalAddSub, addWithCarry64_add, State.readReg, State.writeReg, State.readReg64, State.writeReg64,
      State.advancePC, RegFile.read, RegFile.write, Reg.x15, Reg.x19]
  obtain ⟨aPC, aMem, aSP, aStatus, aLocal, aDst⟩ := aEffect
  let b := runDecoded (copyCoordinate 96 0) a
  have bRead : fieldReadableAt a.mem (a.readReg64 .x15 + 96#64) := by
    intro i
    rw [aMem, aLocal, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact xRead i
  have bWrite : fieldWritable a.mem (a.readReg64 .x19 + 0#64) := by
    rw [aMem, aDst]
    exact writes 0
  have bEffect := copyCoordinate_effect a 96 0 (by decide) (by decide) bRead bWrite
  change b.pc = _ ∧ b.mem = _ ∧ b.sp = _ ∧ b.status = _ ∧ b.readReg64 .x15 = _ ∧
    b.readReg64 .x19 = _ ∧ _ at bEffect
  obtain ⟨bPC, bMem, bSP, bStatus, bLocal, bDst, _⟩ := bEffect
  rw [aPC] at bPC
  simp only [aMem, aLocal, aDst, BitVec.ofNat_eq_ofNat, BitVec.add_zero] at bMem
  let c := runDecoded (copyCoordinate 0 32) b
  have cRead : fieldReadableAt b.mem (b.readReg64 .x15 + 0#64) := by
    intro i
    rw [bMem, bLocal, aLocal, BitVec.add_zero, copyMemory]
    exact writeWords_canRead _ _ _ _ _ _ (by simpa [fieldReadable, BitVec.add_zero] using yRead i)
  have cWrite : fieldWritable b.mem (b.readReg64 .x19 + 32#64) := by
    intro i
    rw [bMem, bDst, aDst, copyMemory, writeWords_canWrite]
    exact writes 1 i
  have cEffect := copyCoordinate_effect b 0 32 (by decide) (by decide) cRead cWrite
  change c.pc = _ ∧ c.mem = _ ∧ c.sp = _ ∧ c.status = _ ∧ c.readReg64 .x15 = _ ∧
    c.readReg64 .x19 = _ ∧ _ at cEffect
  obtain ⟨cPC, cMem, cSP, cStatus, _, cDst, _⟩ := cEffect
  rw [bPC] at cPC
  simp only [bMem, bLocal, aLocal, bDst, aDst, BitVec.ofNat_eq_ofNat, BitVec.add_zero] at cMem
  have dWrite : fieldWritable c.mem (c.readReg64 .x19 + 64#64) := by
    intro i
    rw [cMem, cDst, bDst, aDst]
    unfold copyMemory
    rw [writeWords_canWrite, writeWords_canWrite]
    exact writes 2 i
  have dEffect := writeOneCoordinate_effect c dWrite
  simp only [shape, run_append]
  change (runDecoded writeOneCoordinate c).pc = _ ∧ (runDecoded writeOneCoordinate c).mem = _ ∧
    (runDecoded writeOneCoordinate c).sp = _ ∧ (runDecoded writeOneCoordinate c).status = _ ∧
    (runDecoded writeOneCoordinate c).readReg64 .x19 = _
  obtain ⟨dPC, dMem, dSP, dStatus, dDst⟩ := dEffect
  refine ⟨?_, ?_, dSP.trans (cSP.trans (bSP.trans aSP)),
    dStatus.trans (cStatus.trans (bStatus.trans aStatus)), dDst.trans (cDst.trans (bDst.trans aDst))⟩
  · rw [dPC, cPC]
    bv_omega
  · rw [dMem, cMem, cDst, bDst, aDst]
    rfl



theorem successfulReturn_effect (s : State)
    (aligned : (((s.sp + 352#64) &&& 15#64) == 0#64) = true)
    (canRead : ∀ i : Fin 12, s.mem.canRead (s.sp + 352#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    let t := runDecoded (success ++ callerLeave 352#12) s
    t.pc = s.mem.read64 (s.sp + 352#64 + 8#64) ∧ t.mem = s.mem ∧
    t.status = s.status ∧ t.readReg64 .x0 = 0#64 ∧ t.sp = s.sp + 448#64 ∧
    ∀ i : Fin 12, t.readReg64 (Crypto.HMACSHA256.ARM64.savedRegister i.val) =
      s.mem.read64 (s.sp + 352#64 + BitVec.ofNat 64 (8 * i.val)) := by
  let ready := runDecoded success s
  have r := success_effect s
  obtain ⟨_, mem, sp, live, result⟩ := r
  have aligned' : (((ready.sp + 352#64) &&& 15#64) == 0#64) = true := by
    change (((ready.sp + 352#64) &&& 15#64) == 0#64) = true
    rw [show ready.sp = s.sp from sp]
    exact aligned
  have canRead' (i : Fin 12) :
      ready.mem.canRead (ready.sp + 352#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [show ready.mem = s.mem from mem, show ready.sp = s.sp from sp]
    exact canRead i
  simp only [run_append]
  have final := leave_caller ready 352#12 aligned' canRead'
  rw [final]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ready.mem.read64 (ready.sp + 352#64 + 8#64) = _
    rw [mem, sp]
  · exact mem
  · exact live
  · exact result
  · change ready.sp + 352#64 + 96#64 = _
    rw [sp]
    bv_omega
  · intro i
    rw [Crypto.HMACSHA256.ARM64.restored_register]
    change ready.mem.read64 (ready.sp + 352#64 + BitVec.ofNat 64 (8 * i.val)) = _
    rw [mem, sp]


end Crypto.Ed25519.PointDecode.ARM64
