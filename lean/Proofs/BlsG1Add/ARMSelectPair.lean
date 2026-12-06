import Proofs.BlsG1Add.ARMSelectCode
import Proofs.BlsG1Add.Select

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

namespace Crypto.BlsG1Add.ARM64

open Arm64 (State Reg)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305 (Word)

def originalFirst (s : State) := s.readReg64 .x0
def originalSecond (s : State) := s.readReg64 .x1
def destination (s : State) := s.readReg64 .x2
def generalCandidate (s : State) := s.readReg64 .x9
def doubleCandidate (s : State) := s.readReg64 .x10
def infinityCandidate (s : State) := s.readReg64 .x11

def selectWord (s : State) (offset : Word) : Word :=
  select (s.readReg64 .x7 != 0) (s.readReg64 .x6 != 0)
    (s.readReg64 .x5 != 0) (s.readReg64 .x4 != 0)
    (s.mem.read64 (originalFirst s + offset)) (s.mem.read64 (originalSecond s + offset))
    (s.mem.read64 (generalCandidate s + offset)) (s.mem.read64 (doubleCandidate s + offset))
    (s.mem.read64 (infinityCandidate s + offset))

structure PairReads (m : Arm64.Memory) (p : Word) : Prop where
  low : m.canRead p 8 = true
  high : m.canRead (p + 8#64) 8 = true

structure PairWrites (m : Arm64.Memory) (p : Word) : Prop where
  low : m.canWrite p 8 = true
  high : m.canWrite (p + 8#64) 8 = true

structure PairEffect (s t : State) : Prop where
  memory : t.mem = (s.mem.write64 (destination s) (selectWord s 0#64)).write64
      (destination s + 8#64) (selectWord s 8#64)
  first : originalFirst t = originalFirst s + 16#64
  second : originalSecond t = originalSecond s + 16#64
  target : destination t = destination s + 16#64
  generic : generalCandidate t = generalCandidate s + 16#64
  doubled : doubleCandidate t = doubleCandidate s + 16#64
  infinity : infinityCandidate t = infinityCandidate s + 16#64
  pc : t.pc = s.pc + 72#64
  sp : t.sp = s.sp
  counter : t.readReg64 .x12 = s.readReg64 .x12
  sameS : t.readReg64 .x4 = s.readReg64 .x4
  sameU : t.readReg64 .x5 = s.readReg64 .x5
  secondInfinity : t.readReg64 .x6 = s.readReg64 .x6
  firstInfinity : t.readReg64 .x7 = s.readReg64 .x7
  ret : t.readReg64 .lr = s.readReg64 .lr
  live : t.status = s.status

private theorem zero_cmp (w : BitVec 64) :
    (Arm64.evalAddSub .W64 .SUBS w 0).2.map Arm64.PState.z = some (w == 0#64) := by
  have same : BitVec.setWidth 64 (1#65 + (18446744073709551615#65 + BitVec.setWidth 65 w)) = w := by
    bv_kernel
  simp [Arm64.evalAddSub, Arm64.AddWithCarry64, same]

private theorem cmp_eq (x : Word) :
    (Arm64.AddWithCarry64 x 18446744073709551615#64 true).2.z = (x == 0#64) := by
  have exactFlags := zero_cmp x
  change some (Arm64.AddWithCarry64 x 18446744073709551615#64 true).2.z = some (x == 0#64) at exactFlags
  exact Option.some.inj exactFlags

theorem pair_effect (s : State)
    (first : PairReads s.mem (originalFirst s)) (second : PairReads s.mem (originalSecond s))
    (gen : PairReads s.mem (generalCandidate s)) (dbl : PairReads s.mem (doubleCandidate s))
    (inf : PairReads s.mem (infinityCandidate s)) (target : PairWrites s.mem (destination s)) :
    PairEffect s (runDecoded selectionPair s) := by
  rcases first with ⟨f₀, f₁⟩
  rcases second with ⟨q₀, q₁⟩
  rcases gen with ⟨g₀, g₁⟩
  rcases dbl with ⟨d₀, d₁⟩
  rcases inf with ⟨i₀, i₁⟩
  rcases target with ⟨w₀, w₁⟩
  simp (config := {decide := true}) [originalFirst, originalSecond, destination,
    generalCandidate, doubleCandidate, infinityCandidate, State.readReg64, Arm64.RegFile.read]
    at f₀ f₁ q₀ q₁ g₀ g₁ d₀ d₁ i₀ i₁ w₀ w₁
  constructor <;>
    simp (config := {decide := true}) [selectionPair, compare, choosePair, loadPair, selectWord, select,
      originalFirst, originalSecond, destination, generalCandidate, doubleCandidate, infinityCandidate,
      runDecoded, Arm64.execInstWithSvc, Arm64.execStp, Arm64.execLdp, Arm64.execCondSelect,
      Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.ConditionHolds, cmp_eq,
      Arm64.evalAddrMode, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
      State.writeReg, State.writeReg64, State.readReg, State.readReg64, State.advancePC, State.setMem,
      State.setPState, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Memory.readSized,
      Arm64.Memory.writeSized, f₀, f₁, q₀, q₁, g₀, g₁, d₀, d₁, i₀, i₁, w₀, w₁, BitVec.add_assoc]

end Crypto.BlsG1Add.ARM64
