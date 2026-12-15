import Proofs.Secp256k1LiftX.ARMCopyRun
import Proofs.Secp256k1LiftX.Parity

namespace Crypto.Secp256k1.LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Arm64
open Crypto.Poly1305.ARM64 (checkStraightLine)

def parityCode : List Instr :=
  [.ldr .W64 .X64 false .x9 (.Offset .sp 96),
   .logicalShift .W64 .EOR .x9 .x9 .x21 .LSL 0,
   .tbz .W32 false .x9 0 36#64]

def parityRead := parityCode.take 2
def parityJump : Instr := .tbz .W32 false .x9 0 36#64

theorem parity_checked : checkStraightLine wrapperImage 372 parityRead = true ∧
    ((wrapperImage 0).readWordOff 380).bind Arm64.decode = some parityJump := by decide +kernel

def keep (s : State) := sameParity (s.mem.read64 (s.sp + 96#64)) (s.readReg64 .x21)

structure ParityResult (s t : State) : Prop where
  memory : t.mem = s.mem
  pc : t.pc = s.pc + if keep s then 44#64 else 12#64
  stack : t.sp = s.sp
  input : t.readReg64 .x20 = s.readReg64 .x20
  output : t.readReg64 .x19 = s.readReg64 .x19
  pool : t.readReg64 .x28 = s.readReg64 .x28
  tag : t.readReg64 .x21 = s.readReg64 .x21
  live : t.status = s.status

theorem parity_result (s : State) (align : (s.sp &&& 15#64) = 0)
    (read : s.mem.canRead (s.sp + 96#64) 8 = true) : ParityResult s (runDecoded parityCode s) := by
  by_cases b : (s.mem.read64 (s.sp + 96#64))[0] = (s.regs.regs 21#5)[0] <;>
    constructor <;> simp (config := {decide := true}) [parityCode,runDecoded,execInstWithSvc,execLdr,
    evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,Memory.readSized,State.spAligned,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,
    Reg.x9,Reg.x19,Reg.x20,Reg.x21,Reg.x28,State.advancePC,State.setPC,
    evalLogical,shiftVal,shift64,keep,sameParity,align,read,b,BitVec.add_assoc]

end Crypto.Secp256k1.LiftX.ARM64
