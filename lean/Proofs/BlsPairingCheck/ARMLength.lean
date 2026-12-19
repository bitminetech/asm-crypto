import Proofs.BlsPairingCheck.ARMFinalRun
import Proofs.BlsPairingCheck.Write

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.ARM64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)

variable {start s t u : Arm64.State} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
open EthLib.Cryptography.Bls (Fp12)
open Crypto.BlsMillerLoop (Acc record)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Arm64 (Instr)

def lengthCode : List Arm64.Instr := finalArgs.take 2

theorem length_checked : checkStraightLine program 516 lengthCode = true := by
  decide +kernel
theorem length_effect (h : Pointers l i n k s) (can : s.mem.canWrite l.queue 8 = true) :
    let t := runDecoded lengthCode s
    Preserved s t ∧ t.pc = s.pc + 8#64 ∧ memory t = (memory s).write64 l.queue 2888#64 ∧
    Pointers l i n k t := by
  dsimp only
  obtain ⟨work,output,remaining,current,count⟩ := h
  simp (config := {decide := true}) [Arm64.State.readReg64,Arm64.RegFile.read] at work output remaining current count
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,⟨?_,?_,?_,?_,?_⟩⟩
  all_goals simp (config := {decide := true}) [lengthCode,finalArgs,runDecoded,Arm64.execInstWithSvc,
    Arm64.execMoveWide,Arm64.execStr,Arm64.evalAddrMode,Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned,Arm64.AddrMode.baseReg,Arm64.State.writeReg,
    Arm64.State.readReg64,Arm64.State.writeReg64,Arm64.RegFile.read,Arm64.RegFile.write,
    Arm64.State.advancePC,Arm64.State.setMem,Arm64.Memory.writeSized,memory,BlsMillerLoop.ARM64.memory,
    work,Layout.queue,BitVec.add_assoc] at can ⊢
  all_goals simp [can,work,output,remaining,current,count]

#print axioms length_checked
#print axioms length_effect

end Crypto.BlsPairingCheck.ARM64
