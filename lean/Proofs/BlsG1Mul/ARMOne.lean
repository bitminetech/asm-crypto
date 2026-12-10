import Proofs.BlsG1Mul.ARMCode
import Proofs.BlsG1Neg.ARM64CopyMemory

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Mul.ARM64
open Arm64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.BlsG1Neg.ARM64 (pairCode copiedPairs copy_pairs copy_pairs_memory WordGrants copyRegion)
open Crypto.Poly1305.ARM64 (run_append checkStraightLine routineImage)
open Crypto.HMACSHA256.ARM64 (writeWords)

def oneSetup (delta : BitVec 64) (off : BitVec 12) : List Instr :=
  [.adr false .x11 delta, .addSubImm .W64 .ADD .x11 .x11 56 false,
   .addSubImm .W64 .ADD .x12 .sp off false]

def oneCode (delta : BitVec 64) (off : BitVec 12) : List Instr :=
  oneSetup delta off ++ pairCode 3

theorem one_sites :
    checkStraightLine (routineImage Crypto.BlsG1MulImage.arm64Instructions) 44 (oneCode 0xc9bc#64 0) = true ∧
    checkStraightLine (routineImage Crypto.BlsG1MulImage.arm64Instructions) 80 (oneCode 0xc998#64 48) = true ∧
    checkStraightLine (routineImage Crypto.BlsG1MulImage.arm64Instructions) 148 (oneCode 0xc954#64 144) = true ∧
    checkStraightLine (routineImage Crypto.BlsG1MulImage.arm64Instructions) 184 (oneCode 0xc930#64 192) = true ∧
    checkStraightLine (routineImage Crypto.BlsG1MulImage.arm64Instructions) 316 (oneCode 0xc8ac#64 144) = true ∧
    checkStraightLine (routineImage Crypto.BlsG1MulImage.arm64Instructions) 352 (oneCode 0xc888#64 192) = true := by
  decide +kernel

def pool (s : State) (delta : BitVec 64) := s.pc + delta + 56#64
def destination (s : State) (off : BitVec 12) := s.sp + off.zeroExtend 64

def oneStarted (s : State) (delta : BitVec 64) (off : BitVec 12) := runDecoded (oneSetup delta off) s

structure OneStarted (s t : State) (delta : BitVec 64) (off : BitVec 12) : Prop where
  pool : t.readReg64 .x11 = pool s delta
  destination : t.readReg64 .x12 = destination s off
  mem : t.mem = s.mem
  stack : t.sp = s.sp
  pc : t.pc = s.pc + 12#64
  status : t.status = s.status

theorem one_start (s : State) (delta : BitVec 64) (off : BitVec 12) :
    OneStarted s (oneStarted s delta off) delta off := by
  constructor <;> simp (config := {decide := true}) [oneStarted, oneSetup, pool, destination, runDecoded,
    execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.advancePC, RegFile.read, RegFile.write, addWithCarry64_add, BitVec.add_assoc]

theorem one_memory (s : State) (delta : BitVec 64) (off : BitVec 12)
    (srcValid : (copyRegion (pool s delta) 3).Valid)
    (dstValid : (copyRegion (destination s off) 3).Valid)
    (disjoint : (copyRegion (pool s delta) 3).Disjoint (copyRegion (destination s off) 3))
    (grants : WordGrants s.mem (pool s delta) (destination s off) 6) :
    (runDecoded (oneCode delta off) s).mem = writeWords s.mem (destination s off)
      (fun i => s.mem.read64 (pool s delta + BitVec.ofNat 64 (8 * i))) 6 := by
  have start := one_start s delta off
  let t := oneStarted s delta off
  have tg : WordGrants t.mem (t.readReg64 .x11) (t.readReg64 .x12) 6 := by
    rw [start.mem, start.pool, start.destination]
    exact grants
  have sv : (copyRegion (t.readReg64 .x11) 3).Valid := by rwa [start.pool]
  have dv : (copyRegion (t.readReg64 .x12) 3).Valid := by rwa [start.destination]
  have sep : (copyRegion (t.readReg64 .x11) 3).Disjoint (copyRegion (t.readReg64 .x12) 3) := by
    rwa [start.pool, start.destination]
  rw [oneCode, run_append]
  change (runDecoded (pairCode 3) t).mem = _
  rw [copy_pairs 3 t tg, copy_pairs_memory 3 t sv dv sep, start.mem, start.pool, start.destination]

#print axioms one_sites
#print axioms one_start
#print axioms one_memory
end Crypto.BlsG1Mul.ARM64
