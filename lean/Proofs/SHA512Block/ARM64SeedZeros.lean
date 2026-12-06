import Proofs.SHA512Block.ARM64SeedMarker

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine)
open Crypto.Reference.SHA512Block (Word)

def zeroTestCode : List Arm64.Instr :=
  [.addSubImm .W64 .SUBS .xzr .x10 128#12 false, .bCond .CS 16#64]

def zeroByteCode : List Arm64.Instr :=
  [.str .B8 .xzr (.RegOffset .x21 .x10 .UXTX 0), .addSubImm .W64 .ADD .x10 .x10 1#12 false,
    .b (-16#64)]

def zeroTestImage := (Crypto.SHA512SeedImage.ARM64.final.drop 15).take 2
def zeroByteImage := (Crypto.SHA512SeedImage.ARM64.final.drop 17).take 3

theorem seedZeros_decodes :
    checkStraightLine (routineImage zeroTestImage) 0 zeroTestCode = true ∧
      checkStraightLine (routineImage zeroByteImage) 0 zeroByteCode = true := by decide +kernel

private theorem zeroTestFlag : ∀ i : Fin 129,
    Arm64.ConditionHolds .CS
      (Arm64.AddWithCarry64 (BitVec.ofNat 64 i.val) 18446744073709551487#64 true).2 =
      decide (i.val = 128) := by decide +kernel

structure ZeroTestView (s out : Arm64.State) (i : Fin 129) : Prop where
  mem : out.mem = s.mem
  regs : out.regs = s.regs
  stack : out.sp = s.sp
  pc : out.pc = s.pc + (if i.val = 128 then 20#64 else 8#64)
  status : out.status = s.status

set_option maxHeartbeats 2000000 in
theorem zeroTest_effect (s : Arm64.State) (i : Fin 129)
    (index : s.readReg64 .x10 = BitVec.ofNat 64 i.val) :
    ZeroTestView s (runDecoded zeroTestCode s) i := by
  have count : s.readReg .W64 .x10 = BitVec.ofNat 64 i.val := index
  have test := zeroTestFlag i
  by_cases stop : i.val = 128 <;> constructor <;>
    simp (config := {decide := true}) [zeroTestCode, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
      Arm64.State.writeReg, Arm64.State.setPState, Arm64.State.advancePC, Arm64.State.setPC,
      count, test, stop, BitVec.add_assoc]

structure ZeroByteView (s out : Arm64.State) : Prop where
  mem : out.mem = s.mem.write8 (s.readReg64 .x21 + s.readReg64 .x10) 0
  cursor : out.readReg64 .x10 = s.readReg64 .x10 + 1#64
  buffer : out.readReg64 .x21 = s.readReg64 .x21
  count : out.readReg64 .x9 = s.readReg64 .x9
  context : out.readReg64 .x19 = s.readReg64 .x19
  output : out.readReg64 .x20 = s.readReg64 .x20
  stack : out.sp = s.sp
  pc : out.pc = s.pc - 8#64
  status : out.status = s.status

set_option maxHeartbeats 2500000 in
theorem zeroByte_effect (s : Arm64.State)
    (grant : s.mem.canWrite (s.readReg64 .x21 + s.readReg64 .x10) 1 = true) :
    ZeroByteView s (runDecoded zeroByteCode s) := by
  simp (config := {decide := true}) only [Arm64.State.readReg64, Arm64.RegFile.read, ↓reduceIte] at grant
  constructor <;>
    simp (config := {decide := true}) [zeroByteCode, runDecoded, Arm64.execInstWithSvc, Arm64.execStr,
      Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.evalAddrMode, Arm64.extendVal, Arm64.checkAddrSPAligned,
      Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.State.readReg, Arm64.State.readReg64,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setMem,
      Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Memory.writeSized,
      addWithCarry64_add, grant, BitVec.add_assoc, BitVec.sub_eq_add_neg]

end Crypto.SHA512Block.ARM64
