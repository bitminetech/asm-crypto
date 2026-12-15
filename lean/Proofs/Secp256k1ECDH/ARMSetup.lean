import Proofs.Secp256k1ECDH.ARMRejected
import Proofs.Secp256k1ECDH.ARMCalls
import Proofs.Secp256k1PointMul.ARMCopy

namespace Crypto.Secp256k1.ECDH.ARM64

open Crypto.Secp256k1.PublicKey (valid)

open Arm64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add canWrite_write64)
open Crypto.Secp256k1.PointDouble.ARM64 (copyCoordinate)
open Crypto.P256.PointLoad.ARM64 (limbs)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs writeLimbs wordAt)
open Crypto.HMACSHA256.ARM64 (writeWords)

set_option maxRecDepth 25000
set_option maxHeartbeats 3500000

def storeScalar : List Instr :=
  [.addSubImm .W64 .ADD .x15 .sp 0 false,
   .stp .W64 .x9 .x10 (.Offset .x15 0), .stp .W64 .x11 .x12 (.Offset .x15 16)]

def setupMul := storeScalar

theorem setup_bytes : span 34 3 = setupMul := by decide +kernel

structure ScalarStored (s t : State) : Prop where
  memory : t.mem = writeLimbs s.mem s.sp (limbs s)
  pc : t.pc = s.pc + 12#64
  sp : t.sp = s.sp
  output : t.readReg64 .x20 = s.readReg64 .x20
  live : t.status = s.status

set_option linter.unusedSimpArgs false in
theorem scalar_stored (s : State) (writable : WriteBlock s.mem s.sp) : ScalarStored s (runDecoded storeScalar s) := by
  obtain ⟨a, b, c, d⟩ := writable
  constructor <;> simp (config := {decide := true}) [storeScalar, limbs, runDecoded, execInstWithSvc,
    execAddSubImm, evalAddSub, addWithCarry64_add, execStp, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, evalAddrMode, Memory.writeSized, State.readReg, State.writeReg, State.readReg64,
    State.writeReg64, State.advancePC, State.setMem, RegFile.read, RegFile.write, Reg.x9, Reg.x10, Reg.x11,
    Reg.x12, Reg.x15, Reg.x20, canWrite_write64, writeLimbs, wordAt, writeWords, BitVec.add_assoc, a, b, c, d]

end Crypto.Secp256k1.ECDH.ARM64
