import Proofs.AES128CTR.ARM64Code
import Proofs.AES128CTR.Sbox
import Proofs.Poly1305.ARM64Replay

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine Replay fragment_replay)

def sboxRegister (i : Nat) : Arm64.Reg := .gpr (BitVec.ofNat 5 i)

private def eor (d a b : Nat) : Arm64.Instr :=
  .logicalShift .W64 .EOR (sboxRegister d) (sboxRegister a) (sboxRegister b) .LSL 0

private def andReg (d a b : Nat) : Arm64.Instr :=
  .logicalShift .W64 .AND (sboxRegister d) (sboxRegister a) (sboxRegister b) .LSL 0

private def mov (d a : Nat) : Arm64.Instr :=
  .logicalShift .W64 .ORR (sboxRegister d) .xzr (sboxRegister a) .LSL 0

def squareInputs (s : Arm64.State) : Planes 64 := fun i => s.readReg64 (sboxRegister (1 + i.val))
def squareOutputs (s : Arm64.State) : Planes 64 := fun i => s.readReg64 (sboxRegister (9 + i.val))
def sboxBuffer (s : Arm64.State) : BitVec 64 := s.readReg64 .x0

structure SboxPointers (s out : Arm64.State) : Prop where
  data : sboxBuffer out = sboxBuffer s
  returnAddress : out.readReg64 .lr = s.readReg64 .lr

theorem SboxPointers.trans {a b c : Arm64.State} (ab : SboxPointers a b) (bc : SboxPointers b c) :
    SboxPointers a c := ⟨bc.data.trans ab.data, bc.returnAddress.trans ab.returnAddress⟩

def squareCode : List Arm64.Instr :=
  [eor 9 1 5, eor 9 9 7, eor 10 5 7, eor 10 10 8, eor 11 2 6,
   eor 12 5 6, eor 12 12 7, eor 12 12 8, eor 13 3 5, eor 13 13 8,
   eor 14 6 7, eor 15 4 6, eor 16 7 8]

def timesXCode : List Arm64.Instr :=
  [mov 19 16, mov 16 15, mov 15 14, mov 14 13, eor 13 12 19,
   eor 12 11 19, mov 11 10, eor 10 9 19, mov 9 19]

def coefficientCode : List Arm64.Instr :=
  ([0, 1, 2, 3, 4, 5, 6, 7] : List Nat).flatMap fun i =>
    [andReg 19 (i + 1) 17, eor (i + 9) (i + 9) 19]

def copyResultCode : List Arm64.Instr :=
  ([0, 1, 2, 3, 4, 5, 6, 7] : List Nat).map fun i => mov (i + 1) (i + 9)

def affineCode : List Arm64.Instr :=
  ([0, 1, 2, 3, 4, 5, 6, 7] : List Nat).flatMap (fun i =>
    let r := i + 1
    eor r (i + 9) ((i + 4) % 8 + 9) ::
      ([5, 6, 7] : List Nat).map (fun j => eor r r ((i + j) % 8 + 9))) ++
    ([1, 2, 6, 7] : List Nat).map fun r =>
      .logicalShift .W64 .ORN (sboxRegister r) .xzr (sboxRegister r) .LSL 0

def squareSites : Vector Nat 7 := #v[0x2c, 0x158, 0x1ac, 0x2c8, 0x31c, 0x370, 0x3c4]
def multiplySites : Vector Nat 4 := #v[0xb8, 0x238, 0x440, 0x4f8]

def copyResultSites : List Nat :=
  [0x70, 0x138, 0x18c, 0x1f0, 0x2a8, 0x2fc, 0x350, 0x3a4, 0x3f8, 0x4b0]

private def fragment (offset count : Nat) : List (Array UInt8) :=
  (sboxInstructions.drop (offset / 4)).take count

def squareImage (site : Fin 7) : BitVec 64 → Arm64.Program :=
  routineImage (fragment (squareSites.get site) squareCode.length)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem square_bound (site : Fin 7) :
    checkStraightLine (squareImage site) 0 squareCode = true := by
  fin_cases site <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem multiply_bound (site : Fin 4) :
    checkStraightLine (routineImage (fragment (multiplySites.get site) timesXCode.length)) 0 timesXCode = true ∧
    checkStraightLine (routineImage (fragment (multiplySites.get site + 40) coefficientCode.length))
      0 coefficientCode = true := by
  fin_cases site <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem sbox_affine_bound :
    checkStraightLine (routineImage (fragment 0x568 affineCode.length)) 0 affineCode = true ∧
      copyResultSites.all (fun offset =>
        checkStraightLine (routineImage (fragment offset copyResultCode.length)) 0 copyResultCode) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem copy_result_effect (s : Arm64.State) :
    let out := runDecoded copyResultCode s
    squareInputs out = squareOutputs s ∧ out.mem = s.mem ∧ out.status = s.status ∧
      out.sp = s.sp ∧ out.pc = s.pc + 32#64 := by
  constructor
  · funext i
    fin_cases i <;> simp (config := {decide := true}) [copyResultCode, squareInputs, squareOutputs,
      runDecoded, mov, sboxRegister, Arm64.execInstWithSvc, Arm64.evalLogical, Arm64.State.readReg,
      Arm64.State.writeReg, Arm64.shiftVal, Arm64.shift64]
  · simp (config := {decide := true}) [copyResultCode, runDecoded, mov, sboxRegister,
      Arm64.execInstWithSvc, Arm64.evalLogical, Arm64.State.readReg, Arm64.State.writeReg,
      Arm64.shiftVal, Arm64.shift64, BitVec.add_assoc]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
theorem affine_effect (s : Arm64.State) :
    let out := runDecoded affineCode s
    squareInputs out = affine (squareOutputs s) ∧ out.mem = s.mem ∧ out.status = s.status ∧
      out.sp = s.sp ∧ out.pc = s.pc + 144#64 := by
  constructor
  · funext i
    fin_cases i <;> simp (config := {decide := true}) [affineCode, squareInputs, squareOutputs, affine,
      runDecoded, eor, sboxRegister, Arm64.execInstWithSvc, Arm64.evalLogical, Arm64.State.readReg,
      Arm64.State.writeReg, Arm64.shiftVal, Arm64.shift64]
  · simp (config := {decide := true}) [affineCode, runDecoded, eor, sboxRegister,
      Arm64.execInstWithSvc, Arm64.evalLogical, Arm64.State.readReg, Arm64.State.writeReg,
      Arm64.shiftVal, Arm64.shift64, BitVec.add_assoc]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem sbox_arithmetic_preserves_buffers (s : Arm64.State) :
    let squared := runDecoded squareCode s
    let copied := runDecoded copyResultCode s
    let transformed := runDecoded affineCode s
    squareInputs squared = squareInputs s ∧ squareOutputs copied = squareOutputs s ∧
      squareOutputs transformed = squareOutputs s := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    funext i
    fin_cases i <;> simp (config := {decide := true}) [squareCode, copyResultCode, affineCode, squareInputs,
      squareOutputs, runDecoded, eor, mov, sboxRegister, Arm64.execInstWithSvc, Arm64.evalLogical,
      Arm64.State.readReg, Arm64.State.writeReg, Arm64.shiftVal, Arm64.shift64]

set_option maxRecDepth 4096 in
theorem sbox_arithmetic_preserves_pointers (s : Arm64.State) :
    SboxPointers s (runDecoded squareCode s) ∧ SboxPointers s (runDecoded copyResultCode s) ∧
      SboxPointers s (runDecoded affineCode s) ∧ SboxPointers s (runDecoded timesXCode s) ∧
      SboxPointers s (runDecoded coefficientCode s) := by
  exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2600000 in
theorem square_effect (s : Arm64.State) :
    let out := runDecoded squareCode s
    squareOutputs out = square (squareInputs s) ∧ out.mem = s.mem ∧
      out.status = s.status ∧ out.sp = s.sp ∧ out.pc = s.pc + 52#64 := by
  constructor
  · funext i
    fin_cases i <;>
      simp (config := {decide := true}) [squareCode, squareInputs, squareOutputs, runDecoded, square,
        Vector.get, eor, sboxRegister, Arm64.execInstWithSvc, Arm64.evalLogical, Arm64.State.readReg,
        Arm64.State.writeReg, Arm64.shiftVal, Arm64.shift64]
  · simp (config := {decide := true}) [squareCode, runDecoded, eor, sboxRegister, Arm64.execInstWithSvc,
      Arm64.evalLogical, Arm64.State.readReg, Arm64.State.writeReg, Arm64.shiftVal, Arm64.shift64,
      BitVec.add_assoc]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem timesX_effect (s : Arm64.State) :
    let out := runDecoded timesXCode s
    squareOutputs out = timesX (squareOutputs s) ∧ out.mem = s.mem ∧
      out.status = s.status ∧ out.sp = s.sp ∧ out.pc = s.pc + 36#64 := by
  constructor
  · funext i
    fin_cases i <;>
      simp (config := {decide := true}) [timesXCode, squareOutputs, runDecoded, timesX, Vector.get,
        eor, mov, sboxRegister, Arm64.execInstWithSvc, Arm64.evalLogical, Arm64.State.readReg,
        Arm64.State.writeReg, Arm64.shiftVal, Arm64.shift64]
  · simp (config := {decide := true}) [timesXCode, runDecoded, eor, mov, sboxRegister, Arm64.execInstWithSvc,
      Arm64.evalLogical, Arm64.State.readReg, Arm64.State.writeReg, Arm64.shiftVal, Arm64.shift64,
      BitVec.add_assoc]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2600000 in
theorem coefficient_effect (s : Arm64.State) :
    let out := runDecoded coefficientCode s
    squareOutputs out = (fun i => squareOutputs s i ^^^ (squareInputs s i &&& s.readReg64 .x17)) ∧
      out.mem = s.mem ∧ out.status = s.status ∧ out.sp = s.sp ∧ out.pc = s.pc + 64#64 := by
  constructor
  · funext i
    fin_cases i <;>
      simp (config := {decide := true}) [coefficientCode, squareInputs, squareOutputs, runDecoded, eor,
        andReg, sboxRegister, Arm64.Reg.x17, Arm64.execInstWithSvc, Arm64.evalLogical, Arm64.State.readReg,
        Arm64.State.writeReg, Arm64.shiftVal, Arm64.shift64]
  · simp (config := {decide := true}) [coefficientCode, runDecoded, eor, andReg, sboxRegister,
      Arm64.execInstWithSvc, Arm64.evalLogical, Arm64.State.readReg, Arm64.State.writeReg,
      Arm64.shiftVal, Arm64.shift64, BitVec.add_assoc]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem timesX_registers (s : Arm64.State) :
    let out := runDecoded timesXCode s
    squareInputs out = squareInputs s ∧ out.readReg64 .x20 = s.readReg64 .x20 ∧
      out.readReg64 .x21 = s.readReg64 .x21 := by
  refine ⟨?_, ?_, ?_⟩
  · funext i
    fin_cases i <;> simp (config := {decide := true}) [timesXCode, squareInputs, runDecoded, eor,
      mov, sboxRegister, Arm64.execInstWithSvc, Arm64.evalLogical, Arm64.State.readReg,
      Arm64.State.writeReg, Arm64.shiftVal, Arm64.shift64]
  all_goals
    simp (config := {decide := true}) [timesXCode, runDecoded, eor, mov, sboxRegister,
      Arm64.execInstWithSvc, Arm64.evalLogical, Arm64.State.readReg, Arm64.State.writeReg,
      Arm64.shiftVal, Arm64.shift64, Arm64.Reg.x20, Arm64.Reg.x21]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem coefficient_registers (s : Arm64.State) :
    let out := runDecoded coefficientCode s
    squareInputs out = squareInputs s ∧ out.readReg64 .x20 = s.readReg64 .x20 ∧
      out.readReg64 .x21 = s.readReg64 .x21 := by
  refine ⟨?_, ?_, ?_⟩
  · funext i
    fin_cases i <;> simp (config := {decide := true}) [coefficientCode, squareInputs, runDecoded,
      eor, andReg, sboxRegister, Arm64.execInstWithSvc, Arm64.evalLogical, Arm64.State.readReg,
      Arm64.State.writeReg, Arm64.shiftVal, Arm64.shift64]
  all_goals
    simp (config := {decide := true}) [coefficientCode, runDecoded, eor, andReg, sboxRegister,
      Arm64.execInstWithSvc, Arm64.evalLogical, Arm64.State.readReg, Arm64.State.writeReg,
      Arm64.shiftVal, Arm64.shift64, Arm64.Reg.x20, Arm64.Reg.x21]

theorem square_replay (s : Arm64.State) (base : BitVec 64) (site : Fin 7)
    (pc : s.pc = base + BitVec.ofNat 64 (squareSites.get site))
    (loaded : (squareImage site (base + BitVec.ofNat 64 (squareSites.get site))).CodeLoaded s.mem)
    (live : s.status = .Running) :
    ∃ events, Replay (squareImage site (base + BitVec.ofNat 64 (squareSites.get site)))
      s squareCode events (runDecoded squareCode s) :=
  fragment_replay (square_bound site) (by simpa using pc) loaded ((square_effect s).2.2.1.trans live)

end Crypto.AES128CTR.ARM64
