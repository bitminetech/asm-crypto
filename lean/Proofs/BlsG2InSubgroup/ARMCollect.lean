import Proofs.BlsG2InSubgroup.ARMRun
import Proofs.BlsG2InSubgroup.Flag

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5500000

namespace Crypto.BlsG2InSubgroup.ARM64
open Arm64 (Instr State Reg)
open Crypto.BlsG2InSubgroupImage
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305 (Word)

open Arm64
open Crypto.ARM64.Imported (dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents_append enteredState save_code_events
  restore_code_events enter_code decodedEvents_length)
open Crypto.Poly1305.ARM64 (run_append)


def offset (i : Nat) := BitVec.ofNat 64 (192 + 8 * i)
def scan (n : Nat) : List Instr :=
  .moveWide .W64 .MOVZ .x9 0 0 :: (List.range n).flatMap foldLimb

def loadEvents (pc sp addr : Word) : Trace :=
  [⟨pc,pc+4#64,sp,sp,[⟨false,addr,8⟩]⟩,⟨pc+4#64,pc+8#64,sp,sp,[]⟩]
def position (pc : Word) : Nat → Word
  | 0 => pc+4#64
  | i+1 => position pc i + 8#64
def scanEvents (pc sp ptr : Word) : Nat → Trace
  | 0 => [⟨pc,pc+4#64,sp,sp,[]⟩]
  | i+1 => scanEvents pc sp ptr i ++ loadEvents (position pc i) sp (ptr+offset i)

structure Scanned (s t : State) (acc pc : Word) : Prop where
  pcEq : t.pc = pc
  sp : t.sp = s.sp
  mem : t.mem = s.mem
  live : t.status = s.status
  dst : t.readReg64 .x19 = s.readReg64 .x19
  flag : t.readReg64 .x22 = s.readReg64 .x22
  value : t.readReg64 .x9 = acc

theorem limb_effect (s : State) (i : Nat)
    (r : s.mem.canRead (s.readReg64 .x19 + offset i) 8 = true) :
    Scanned s (runDecoded (foldLimb i) s)
      (s.readReg64 .x9 ||| s.mem.read64 (s.readReg64 .x19 + offset i)) (s.pc+8#64) ∧
    decodedEvents (foldLimb i) s = loadEvents s.pc s.sp (s.readReg64 .x19 + offset i) := by
  simp (config := {decide := true}) [offset,State.readReg64,RegFile.read] at r
  constructor
  case' left => constructor
  all_goals
    simp (config := {decide := true}) [offset,foldLimb,loadEvents,runDecoded,decodedEvents,
      instructionObservation,dataAccesses,execInstWithSvc,execLogicalShift,evalLogical,shiftVal,
      shift64,execLdr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,
      State.readReg,State.writeReg,State.readReg64,State.writeReg64,RegFile.read,
      RegFile.write,State.advancePC,Memory.readSized,BitVec.add_assoc,r]

theorem scan_effect (s : State) (n : Nat)
    (reads : ∀ i < n, s.mem.canRead (s.readReg64 .x19 + offset i) 8 = true) :
    Scanned s (runDecoded (scan n) s) (accum s.mem (s.readReg64 .x19) n) (position s.pc n) ∧
    decodedEvents (scan n) s = scanEvents s.pc s.sp (s.readReg64 .x19) n := by
  induction n with
  | zero =>
    constructor
    · constructor <;> rfl
    · rfl
  | succ n ih =>
    obtain ⟨a,b⟩ := ih (fun i hi => reads i (by omega))
    have r := limb_effect (runDecoded (scan n) s) n (by rw [a.mem,a.dst]; exact reads n (by omega))
    have more : scan (n+1) = scan n ++ foldLimb n := by simp [scan,List.range_succ]
    rw [more,run_append,decodedEvents_append,b,r.2,scanEvents,a.pcEq,a.sp,a.dst]
    refine ⟨⟨r.1.pcEq.trans (by rw [a.pcEq];rfl),r.1.sp.trans a.sp,r.1.mem.trans a.mem,
      r.1.live.trans a.live,r.1.dst.trans a.dst,r.1.flag.trans a.flag,?_⟩,rfl⟩
    rw [r.1.value,a.value,a.mem,a.dst]
    rfl

#print axioms scan_effect
end Crypto.BlsG2InSubgroup.ARM64
