import Proofs.P256PointLoad.ARMReplay

namespace Crypto.P256.PointLoad.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (run_append checkStraightLine)
open Crypto.Kzg.FrFromDigest (digestWords)

set_option maxRecDepth 16000
set_option maxHeartbeats 7500000

private def loadedAt (s : State) (p : BitVec 64) :=
  runDecoded loadCoordinate (s.writeReg64 .x15 p |>.advancePC)

def checkCore (offset : BitVec 12) : List Instr :=
  [coordinateAddress offset] ++ loadCoordinate ++ readModulus ++ compareModulus

def checkX : List Instr := checkCore 1 ++ [xReject]

def checkY : List Instr := checkCore 33 ++ [.moveWide .W64 .MOVZ .x0 5 0, yReject]

theorem check_x_image : checkStraightLine codeImage 60 checkX = true := by decide +kernel

theorem check_y_image : checkStraightLine codeImage 128 checkY = true := by decide +kernel

private theorem address_effect (s : State) (offset : BitVec 12) :
    runDecoded [coordinateAddress offset] s = (s.writeReg64 .x15 (s.readReg64 .x20 + offset.zeroExtend 64)).advancePC := by
  simp [coordinateAddress, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.State.readReg, Arm64.State.writeReg, addWithCarry64_add]

def coordinateGrants (s : State) (offset : BitVec 12) : Prop :=
  let p := s.readReg64 .x20 + offset.zeroExtend 64
  s.mem.canRead p 8 = true ∧ s.mem.canRead (p + 8#64) 8 = true ∧
    s.mem.canRead (p + 16#64) 8 = true ∧ s.mem.canRead (p + 24#64) 8 = true

structure CoordinateCheck (offset : BitVec 12) (s t : State) : Prop where
  value : limbs t = digestWords s.mem (s.readReg64 .x20 + offset.zeroExtend 64)
  carry : t.pstate.c = false ↔ (limbs t).value < (modulusWordsAt s).value
  pool : t.readReg64 .x28 = s.readReg64 .x28
  input : t.readReg64 .x20 = s.readReg64 .x20
  output : t.readReg64 .x19 = s.readReg64 .x19
  code : t.readReg64 .x0 = s.readReg64 .x0
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  pc : t.pc = s.pc + 52#64
  running : t.status = s.status

theorem check_core_effect (s : State) (offset : BitVec 12)
    (coordinate : coordinateGrants s offset) (pool : modulusGrants s) :
    CoordinateCheck offset s (runDecoded (checkCore offset) s) := by
  let p := s.readReg64 .x20 + offset.zeroExtend 64
  let ptr := (s.writeReg64 .x15 p).advancePC
  let loaded := loadedAt s p
  let withPrime := runDecoded readModulus loaded
  let compared := runDecoded compareModulus withPrime
  have inputPtr : ptr.readReg64 .x15 = p := by
    simp [ptr, Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.RegFile.write,
      Arm64.State.advancePC, Arm64.RegFile.read]
  have ptrKeeps (reg : BitVec 5) (outside : reg ≠ 15#5) :
      ptr.readReg64 (.gpr reg) = s.readReg64 (.gpr reg) := by
    simp [ptr, Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.RegFile.write,
      Arm64.State.advancePC, Arm64.RegFile.read, outside]
  have readPermissions : CoordinateGrants ptr := by
    obtain ⟨a, b, c, d⟩ := coordinate
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [inputPtr]
    exacts [a, b, c, d]
  have coordinates := read_coordinate ptr readPermissions
  have coordinateMem : loaded.mem = s.mem := coordinates.memory
  have poolPtr : loaded.readReg64 .x28 = s.readReg64 .x28 := coordinates.pool.trans (ptrKeeps 28 (by decide))
  have modulusPermissions : modulusGrants loaded := by
    have ptrEq : loaded.regs.regs 28#5 = s.regs.regs 28#5 := poolPtr
    simpa only [modulusGrants, coordinateMem, ptrEq] using pool
  have table := modulus_effect loaded modulusPermissions
  have modulusValue : modulusWordsAt loaded = modulusWordsAt s := by
    rw [modulusWordsAt, modulusWordsAt, coordinateMem, poolPtr]
  have checked := compare_effect withPrime
  have liveTag : loaded.status = s.status := coordinates.status
  have sameRegs : compared.regs = withPrime.regs := checked.registers
  have sameStack : compared.sp = withPrime.sp := checked.stack
  have kept (r : Arm64.Reg) : compared.readReg64 r = withPrime.readReg64 r := by
    cases r <;> simp [Arm64.State.readReg64, sameRegs, sameStack]
  have loadedWords : limbs loaded = digestWords ptr.mem (ptr.readReg64 .x15) := coordinates.words
  have afterCoords : limbs loaded = digestWords s.mem p := by rw [loadedWords, inputPtr]; rfl
  simp only [checkCore, run_append, address_effect]
  change CoordinateCheck offset s compared
  have sameLimbs : limbs compared = limbs withPrime := by simp [limbs, kept]
  refine ⟨sameLimbs.trans (table.coordinate.trans afterCoords), ?_,
    (kept .x28).trans (table.pool.trans poolPtr), ?_, ?_, ?_,
    checked.memory.trans (table.memory.trans coordinateMem), checked.stack.trans (table.stack.trans coordinates.stack), ?_,
    checked.status.trans (table.running.trans liveTag)⟩
  · rw [sameLimbs, ← modulusValue, ← table.values]
    exact compare_accept withPrime
  · exact (kept .x20).trans (table.input.trans (coordinates.input.trans (ptrKeeps 20 (by decide))))
  · exact (kept .x19).trans (table.output.trans (coordinates.output.trans (ptrKeeps 19 (by decide))))
  · exact (kept .x0).trans (table.code.trans (coordinates.code.trans (ptrKeeps 0 (by decide))))
  · have loadedPC : loaded.pc = ptr.pc + 24#64 := coordinates.pc
    rw [checked.pc, table.pc, loadedPC]
    change s.pc + 4#64 + 24#64 + 8#64 + 16#64 = _
    simp only [BitVec.add_assoc]
    rfl

end Crypto.P256.PointLoad.ARM64
