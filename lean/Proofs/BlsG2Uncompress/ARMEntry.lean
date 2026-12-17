import Proofs.BlsG2Uncompress.ARMCode
import Proofs.ARM64.LinkedExecution
import Proofs.BlsG2Uncompress.ARMCapture

namespace Crypto.BlsG2Uncompress.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded)
open Crypto.ARM64.Linked (test_bit_step)
open Crypto.ChaCha20.ARM64 (execute)

/-- This wrapper uses a 96-byte register save and 400-byte local region. -/
theorem save_shape : saveArguments = Crypto.BlsG2Uncompress.ARM64.capture := by decide +kernel

theorem save_effect (s : State) (aligned : s.spAligned = true)
    (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (write : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8*i.val)) 8 = true) :
    Crypto.BlsG2Uncompress.ARM64.CaptureFacts s (runDecoded saveArguments s) := by
  rw [save_shape]
  exact Crypto.BlsG2Uncompress.ARM64.capture_effect s aligned frameAligned write

private def loadHeader : Instr := .ldr .W32 .B8 false .x21 (.Offset .x19 0)

theorem read_header_shape : readHeader = [loadHeader] := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem read_header_effect (s : State) (read : s.mem.canRead (s.readReg64 .x19) 1 = true) :
    runDecoded readHeader s =
      (s.writeReg64 .x21 ((s.mem.read8 (s.readReg64 .x19)).zeroExtend 64)).advancePC := by
  rw [read_header_shape]
  change execute loadHeader s = _
  have allowed : s.mem.canRead (s.regs.read 19#5) 1 = true := read
  simp [loadHeader, execute, execInstWithSvc, execLdr, evalAddrMode, allowed,
    checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, State.readReg64, State.writeReg, State.writeReg64,
    Memory.readSized, BitVec.zeroExtend]

private def branchCompressed : Instr := .tbz .W32 false .x21 7 0x2c4
private def branchInfinity : Instr := .tbz .W32 false .x21 6 0x104

theorem test_compressed_shape : testCompressed = [branchCompressed] := by decide +kernel

theorem test_infinity_shape : testInfinity = [branchInfinity] := by decide +kernel

theorem test_compressed_effect (s : State) :
    runDecoded testCompressed s =
      if (s.readReg64 .x21).getLsbD 7 then s.advancePC else s.setPC (s.pc + 0x2c4) := by
  rw [test_compressed_shape]
  change execute branchCompressed s = _
  rw [branchCompressed, test_bit_step]
  cases (s.readReg64 .x21).getLsbD 7 <;> rfl

theorem test_infinity_flag_effect (s : State) :
    runDecoded testInfinity s =
      if (s.readReg64 .x21).getLsbD 6 then s.advancePC else s.setPC (s.pc + 0x104) := by
  rw [test_infinity_shape]
  change execute branchInfinity s = _
  rw [branchInfinity, test_bit_step]
  cases (s.readReg64 .x21).getLsbD 6 <;> rfl

#print axioms save_shape
#print axioms save_effect
#print axioms read_header_shape
#print axioms read_header_effect
#print axioms test_compressed_shape
#print axioms test_infinity_shape
#print axioms test_compressed_effect
#print axioms test_infinity_flag_effect

end Crypto.BlsG2Uncompress.ARM64
