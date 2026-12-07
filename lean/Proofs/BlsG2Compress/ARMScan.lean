import Proofs.BlsG2Compress.ARMCode

namespace Crypto.BlsG2Compress.ARM64

open Arm64 (Instr State)
open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (addImm run_append)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.BlsG1Double.ARM64 (testPair)

def observation (pc sp : Word) (accesses : List DataAccess) : InstructionObservation :=
  ⟨pc, pc + 4#64, sp, sp, accesses⟩

def pairAccesses (address : Word) : List DataAccess :=
  [⟨false, address, 8⟩, ⟨false, address + 8#64, 8⟩]

def scanSetup : List Instr := [addImm .x12 .x19 192, .moveWide .W64 .MOVZ .x9 0#16 0]

def scanPairs : Nat → List Instr
  | 0 => []
  | n+1 => testPair ++ scanPairs n

def pairWords (m : Arm64.Memory) (address : Word) (n : Nat) (acc : Word) : Word :=
  match n with
  | 0 => acc
  | n+1 => pairWords m (address + 16#64) n
    (acc ||| m.read64 address ||| m.read64 (address + 8#64))

def pairEvents (pc sp address : Word) (n : Nat) : List InstructionObservation :=
  match n with
  | 0 => []
  | n+1 =>
    [observation pc sp (pairAccesses address),
      observation (pc + 4#64) sp [], observation (pc + 8#64) sp []] ++
    pairEvents (pc + 12#64) sp (address + 16#64) n

structure ScanStep (s t : State) (address acc pc : Word) : Prop where
  pointer : t.readReg64 .x12 = address
  reduced : t.readReg64 .x9 = acc
  input : t.readReg64 .x19 = s.readReg64 .x19
  output : t.readReg64 .x20 = s.readReg64 .x20
  stack : t.sp = s.sp
  memory : t.mem = s.mem
  pc : t.pc = pc
  live : t.status = s.status

set_option maxRecDepth 12000 in
theorem scan_setup (s : State) :
    ScanStep s (runDecoded scanSetup s) (s.readReg64 .x19 + 192#64) 0 (s.pc + 8#64) ∧
      decodedEvents scanSetup s =
        [observation s.pc s.sp [], observation (s.pc + 4#64) s.sp []] := by
  constructor
  · constructor <;> simp (config := {decide := true}) [scanSetup, addImm, runDecoded,
      Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.execMoveWide,
      State.readReg, State.writeReg, State.writeReg64, State.readReg64, State.advancePC, State.setPC,
      Arm64.RegFile.read, Arm64.RegFile.write, addWithCarry64_add, BitVec.add_assoc]
  · simp (config := {decide := true}) [scanSetup, addImm, decodedEvents, observation,
      instructionObservation, dataAccesses, Arm64.execInstWithSvc, Arm64.execAddSubImm,
      Arm64.evalAddSub, Arm64.execMoveWide, State.readReg, State.writeReg, State.writeReg64,
      State.readReg64, State.advancePC, State.setPC, Arm64.RegFile.read, Arm64.RegFile.write,
      addWithCarry64_add, BitVec.add_assoc]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
theorem scan_pair (s : State)
    (low : s.mem.canRead (s.readReg64 .x12) 8 = true)
    (high : s.mem.canRead (s.readReg64 .x12 + 8#64) 8 = true) :
    ScanStep s (runDecoded testPair s) (s.readReg64 .x12 + 16#64)
      (s.readReg64 .x9 ||| s.mem.read64 (s.readReg64 .x12) |||
        s.mem.read64 (s.readReg64 .x12 + 8#64)) (s.pc + 12#64) ∧
      decodedEvents testPair s = pairEvents s.pc s.sp (s.readReg64 .x12) 1 := by
  simp (config := {decide := true}) only [State.readReg64, Arm64.Reg.x12, Arm64.RegFile.read,
    BitVec.reduceBEq, if_false] at low high
  constructor
  · constructor <;> simp (config := {decide := true}) [testPair, runDecoded, Arm64.execInstWithSvc,
      Arm64.execLdp, Arm64.execLogicalShift, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
      Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.Memory.readSized, Arm64.evalLogical,
      Arm64.shiftVal, Arm64.shift64, State.readReg, State.writeReg, State.readReg64,
      State.writeReg64, State.advancePC, State.setPC, Arm64.RegFile.read, Arm64.RegFile.write,
      Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x19, Arm64.Reg.x20,
      BitVec.add_assoc, low, high]
  · simp (config := {decide := true}) [testPair, decodedEvents, observation, pairEvents, pairAccesses,
      instructionObservation, dataAccesses, Arm64.execInstWithSvc, Arm64.execLdp,
      Arm64.execLogicalShift, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
      Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.Memory.readSized, Arm64.evalLogical,
      Arm64.shiftVal, Arm64.shift64, Arm64.MemWidth.bytes, State.readReg, State.writeReg,
      State.readReg64, State.writeReg64, State.advancePC, State.setPC, Arm64.RegFile.read,
      Arm64.RegFile.write, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12,
      BitVec.add_assoc, low, high]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4500000 in
theorem scan_pairs (n : Nat) (s : State)
    (read : ∀ i < 2 * n, s.mem.canRead
      (s.readReg64 .x12 + BitVec.ofNat 64 (8*i)) 8 = true) :
    ScanStep s (runDecoded (scanPairs n) s)
      (s.readReg64 .x12 + BitVec.ofNat 64 (16*n))
      (pairWords s.mem (s.readReg64 .x12) n (s.readReg64 .x9))
      (s.pc + BitVec.ofNat 64 (12*n)) ∧
      decodedEvents (scanPairs n) s = pairEvents s.pc s.sp (s.readReg64 .x12) n := by
  induction n generalizing s with
  | zero => simp [scanPairs, runDecoded, decodedEvents, pairWords, pairEvents]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    have low := read 0 (by omega)
    have high := read 1 (by omega)
    simp at low
    have ⟨step, observations⟩ := scan_pair s low high
    let t := runDecoded testPair s
    have readRest (i : Nat) (inside : i < 2*n) :
        t.mem.canRead (t.readReg64 .x12 + BitVec.ofNat 64 (8*i)) 8 = true := by
      rw [step.memory, step.pointer, BitVec.add_assoc,
        ← show BitVec.ofNat 64 16 = 16#64 from rfl, ← BitVec.ofNat_add]
      rw [show 16 + 8*i = 8*(i + 2) by omega]
      exact read (i + 2) (by omega)
    have rest := (ih t readRest).1
    have trace := (ih t readRest).2
    have piece : scanPairs (n + 1) = testPair ++ scanPairs n := rfl
    rw [piece, run_append, decodedEvents_append]
    constructor
    · refine ⟨?_, ?_, rest.input.trans step.input, rest.output.trans step.output,
        rest.stack.trans step.stack, rest.memory.trans step.memory, ?_, rest.live.trans step.live⟩
      · calc
          _ = t.readReg64 .x12 + BitVec.ofNat 64 (16*n) := rest.pointer
          _ = s.readReg64 .x12 + BitVec.ofNat 64 (16*(n+1)) := by
            rw [step.pointer, BitVec.add_assoc,
              ← show BitVec.ofNat 64 16 = 16#64 from rfl, ← BitVec.ofNat_add]
            congr 2
            omega
      · calc
          _ = pairWords t.mem (t.readReg64 .x12) n (t.readReg64 .x9) := rest.reduced
          _ = _ := by rw [step.reduced, step.memory, step.pointer]; rfl
      · calc
          _ = t.pc + BitVec.ofNat 64 (12*n) := rest.pc
          _ = s.pc + BitVec.ofNat 64 (12*(n+1)) := by
            rw [step.pc, BitVec.add_assoc,
              ← show BitVec.ofNat 64 12 = 12#64 from rfl, ← BitVec.ofNat_add]
            congr 2
            omega
    · rw [observations, trace, step.pc, step.stack, step.pointer]
      rfl

end Crypto.BlsG2Compress.ARM64
