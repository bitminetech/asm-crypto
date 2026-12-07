import Models.P256PointLoadImage
import Proofs.KzgFrFromBytes.ARMCompare
import Proofs.KzgFrFromDigest.ARMEntry

namespace Crypto.P256.PointLoad.ARM64

set_option maxRecDepth 12000
set_option maxHeartbeats 4900000

open Arm64 (State Instr Reg AddWithCarry64)
open Crypto.ARM64.Imported (runDecoded trace_read_write_reg64)
open Crypto.Kzg.FrFromDigest (digestWords reverse_load_word)
open Crypto.Kzg.FrFromBytes (borrow_limbs)
open Crypto.P256.ModAdd (Word Words subWord subLimbs)

def loadCoordinate : List Instr :=
  [.ldp .W64 false .x12 .x11 (.Offset .x15 0),
   .ldp .W64 false .x10 .x9 (.Offset .x15 16),
   .dataProc1 .W64 .REV .x9 .x9, .dataProc1 .W64 .REV .x10 .x10,
   .dataProc1 .W64 .REV .x11 .x11, .dataProc1 .W64 .REV .x12 .x12]

def compareModulus : List Instr :=
  [.addSubShift .W64 .SUBS .xzr .x9 .x13 .LSL 0,
   .addSubCarry .W64 .SUBS .xzr .x10 .x14,
   .addSubCarry .W64 .SUBS .xzr .x11 .x15,
   .addSubCarry .W64 .SUBS .xzr .x12 .x16]

private def decodedSlice (i count : Nat) :=
  ((PointLoadImage.ARM64.instructions.drop i).take count).mapM Crypto.Keccak256.ARM64.decodeChunk

theorem coordinate_images : decodedSlice 16 6 = some loadCoordinate ∧
    decodedSlice 33 6 = some loadCoordinate := by decide +kernel

theorem comparison_images : decodedSlice 24 4 = some compareModulus ∧
    decodedSlice 41 4 = some compareModulus := by decide +kernel

def limbs (s : State) : Words :=
  ⟨s.readReg64 .x9, s.readReg64 .x10, s.readReg64 .x11, s.readReg64 .x12⟩

def modulusLimbs (s : State) : Words :=
  ⟨s.readReg64 .x13, s.readReg64 .x14, s.readReg64 .x15, s.readReg64 .x16⟩

structure CoordinateGrants (s : State) : Prop where
  first : s.mem.canRead (s.readReg64 .x15) 8 = true
  second : s.mem.canRead (s.readReg64 .x15 + 8#64) 8 = true
  third : s.mem.canRead (s.readReg64 .x15 + 16#64) 8 = true
  fourth : s.mem.canRead (s.readReg64 .x15 + 24#64) 8 = true

structure ReadCoordinate (s t : State) : Prop where
  words : limbs t = digestWords s.mem (s.readReg64 .x15)
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  status : t.status = s.status
  pool : t.readReg64 .x28 = s.readReg64 .x28
  input : t.readReg64 .x20 = s.readReg64 .x20
  output : t.readReg64 .x19 = s.readReg64 .x19
  code : t.readReg64 .x0 = s.readReg64 .x0
  pc : t.pc = s.pc + 24#64

open Arm64 in
theorem read_coordinate (s : State) (grants : CoordinateGrants s) :
    ReadCoordinate s (runDecoded loadCoordinate s) := by
  have a : s.mem.canRead (s.regs.regs 15#5) 8 = true := grants.first
  have b : s.mem.canRead (s.regs.regs 15#5 + 8#64) 8 = true := grants.second
  have c : s.mem.canRead (s.regs.regs 15#5 + 16#64) 8 = true := grants.third
  have d : s.mem.canRead (s.regs.regs 15#5 + 24#64) 8 = true := grants.fourth
  constructor <;> simp (config := {decide := true})
    [loadCoordinate, runDecoded, execInstWithSvc, execLdp, execDataProc1, evalAddrMode,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized,
      State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.setPC,
      State.advancePC, RegFile.read, RegFile.write, Reg.x9, Reg.x10, Reg.x11, Reg.x12, Reg.x15, Reg.x28, Reg.x20, Reg.x19, Reg.x0,
      limbs, digestWords, reverse_load_word, BitVec.add_assoc, a,b,c,d]

private theorem carry_of_sub (a b : Word) (carry : Bool) :
    (AddWithCarry64 a (~~~b) carry).2.c = !(subWord a b (!carry)).2 := by
  simpa only [Bool.not_not] using (Crypto.P256.ModAdd.ARM64.subtract_with_borrow a b (!carry)).2

structure Comparison (s t : State) : Prop where
  carry : t.pstate.c = !(subLimbs (limbs s) (modulusLimbs s)).2
  registers : t.regs = s.regs
  stack : t.sp = s.sp
  memory : t.mem = s.mem
  status : t.status = s.status
  pc : t.pc = s.pc + 16#64

open Arm64 in
theorem compare_effect (s : State) : Comparison s (runDecoded compareModulus s) := by
  constructor <;> simp (config := {decide := true})
    [compareModulus, runDecoded, execInstWithSvc, execAddSubCarry, execAddSubShift, evalAddSub, shiftVal,
      shift64, State.readReg, State.writeReg, trace_read_write_reg64, limbs, modulusLimbs,
      subLimbs, Reg.x9, Reg.x10, Reg.x11, Reg.x12, Reg.x13, Reg.x14, Reg.x15, Reg.x16, Reg.xzr,
      carry_of_sub, State.readReg64, RegFile.read, State.setPState, State.advancePC, BitVec.add_assoc]

theorem compare_accept (s : State) :
    (runDecoded compareModulus s).pstate.c = false ↔ (limbs s).value < (modulusLimbs s).value := by
  rw [(compare_effect s).carry, Bool.not_eq_false', borrow_limbs]

end Crypto.P256.PointLoad.ARM64
