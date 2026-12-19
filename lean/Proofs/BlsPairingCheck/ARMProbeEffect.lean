import Proofs.BlsPairingCheck.ARMProbeStart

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
variable {other : Arm64.State}
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Arm64 (Instr)
open Crypto.ARM64.Imported (instructionObservation dataAccesses addWithCarry64_sub)
open Arm64

variable {q : Probe} {j : Nat} {a : Word}
open Crypto.ARM64.Imported (caller_region_read)

structure ReadResult (l : Layout) (i n k : Nat) (s t : Arm64.State) : Prop where
  fixed : Preserved s t
  same : memory t = memory s
  ptrs : Pointers l i n k t
  pc : t.pc = s.pc + 12#64
  addr : t.readReg64 .x12 = s.readReg64 .x12 + 16#64
  value : t.readReg64 .x9 = (s.readReg64 .x9 ||| (memory s).read64 (s.readReg64 .x12) ||| (memory s).read64 (s.readReg64 .x12 + 8#64))

theorem test_effect (p : Pointers l i n k s) (lo : s.mem.canRead (s.readReg64 .x12) 8 = true)
    (hi : s.mem.canRead (s.readReg64 .x12 + 8#64) 8 = true) :
    ReadResult l i n k s (runDecoded testPair s) := by
  obtain ⟨work,output,remn,cur,num⟩ := p
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at work output remn cur num lo hi
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,⟨?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  all_goals simp (config := {decide := true}) [testPair,runDecoded,execInstWithSvc,execLdp,evalAddrMode,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,execLogicalShift,evalLogical,Memory.readSized,shiftVal,shift64,State.readReg,
    State.readReg64,State.writeReg,State.writeReg64,State.advancePC,RegFile.read,RegFile.write,lo,hi,
    work,output,remn,cur,num,BitVec.add_assoc,memory,BlsMillerLoop.ARM64.memory]

#print axioms test_effect

end Crypto.BlsPairingCheck.ARM64
