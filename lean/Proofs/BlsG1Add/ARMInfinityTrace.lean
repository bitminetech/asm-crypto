import Proofs.BlsG1Add.ARMInfinityFill
import Proofs.BlsG1Double.ARMSelectTrace

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

namespace Crypto.BlsG1Add.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.BlsG1Double.ARM64 (observation pairAccesses)

def copyEvents (pc sp pool target : Word) : List InstructionObservation :=
  [observation pc sp (pairAccesses false pool),
   observation (pc+4#64) sp (pairAccesses true target),
   observation (pc+8#64) sp (pairAccesses true (target+48#64)),
   observation (pc+12#64) sp (pairAccesses true (target+96#64)),
   observation (pc+16#64) sp []]

theorem infinity_pair_trace (s : State) (source : PairReads s.mem (poolPtr s))
    (x : PairWrites s.mem (infinityDst s)) (y : PairWrites s.mem (infinityDst s + 48#64))
    (z : PairWrites s.mem (infinityDst s + 96#64)) :
    decodedEvents materializePair s = copyEvents s.pc s.sp (poolPtr s) (infinityDst s) := by
  rcases source with ⟨r₀, r₁⟩
  rcases x with ⟨x₀, x₁⟩
  rcases y with ⟨y₀, y₁⟩
  rcases z with ⟨z₀, z₁⟩
  simp (config := {decide := true}) [poolPtr, infinityDst, State.readReg64, Arm64.RegFile.read,
    BitVec.add_assoc] at r₀ r₁ x₀ x₁ y₀ y₁ z₀ z₁
  simp (config := {decide := true}) [materializePair, loadPair, copyEvents, observation, pairAccesses, decodedEvents,
      instructionObservation, dataAccesses, Arm64.MemWidth.bytes, poolPtr,
      infinityDst, runDecoded, Crypto.Poly1305.ARM64.addImm, Arm64.execInstWithSvc, Arm64.execLdp,
      Arm64.execStp, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.evalAddrMode,
      Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
      State.writeReg, State.writeReg64, State.readReg, State.readReg64, State.advancePC,
      State.setMem, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Memory.readSized,
      Arm64.Memory.writeSized, addWithCarry64_add, BitVec.add_assoc,
      r₀, r₁, x₀, x₁, y₀, y₁, z₀, z₁]

def fillEvents (pc sp pool target : Word) : Nat → List InstructionObservation
  | 0 => []
  | k+1 => fillEvents pc sp pool target k ++
      copyEvents (pc+BitVec.ofNat 64 (20*k)) sp (pool+BitVec.ofNat 64 (16*k))
        (target+BitVec.ofNat 64 (16*k))

theorem fill_trace (s : State) (rights : FillRights s) (n : Nat) (fits : n ≤ 3) :
    decodedEvents (fillPairs n) s = fillEvents s.pc s.sp (poolPtr s) (infinityDst s) n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    let t := runDecoded (fillPairs k) s
    have past : FillFacts s t k := fill_result s rights k (by omega)
    have rd (j : Fin 6) : t.mem.canRead (poolPtr s+BitVec.ofNat 64 (8*j.val)) 8 = true := by
      rw [past.mem]
      exact reads_after_stores _ _ _ _ _ (rights.poolRead j)
    have wr (j : Fin 18) : t.mem.canWrite (infinityDst s+BitVec.ofNat 64 (8*j.val)) 8 = true := by
      rw [past.mem, writes_after_stores]
      exact rights.targetWrite j
    have off0 : 8*(2*k) = 16*k := by omega
    have off1 : 8*(2*k+1) = 16*k+8 := by omega
    have r0 := rd ⟨2*k, by omega⟩
    have r1 := rd ⟨2*k+1, by omega⟩
    have x0 := wr ⟨2*k, by omega⟩
    have x1 := wr ⟨2*k+1, by omega⟩
    have y0 := wr ⟨2*k+6, by omega⟩
    have y1 := wr ⟨2*k+7, by omega⟩
    have z0 := wr ⟨2*k+12, by omega⟩
    have z1 := wr ⟨2*k+13, by omega⟩
    simp only [off0, off1, show 8*(2*k+6) = 16*k+48 by omega,
      show 8*(2*k+7) = 16*k+48+8 by omega, show 8*(2*k+12) = 16*k+96 by omega,
      show 8*(2*k+13) = 16*k+96+8 by omega, BitVec.ofNat_add, ← BitVec.add_assoc]
      at r0 r1 x0 x1 y0 y1 z0 z1
    have effect := infinity_pair_trace t ⟨past.pool ▸ r0, past.pool ▸ r1⟩
      ⟨past.dest ▸ x0, past.dest ▸ x1⟩ ⟨past.dest ▸ y0, past.dest ▸ y1⟩
      ⟨past.dest ▸ z0, past.dest ▸ z1⟩
    rw [fillPairs, decodedEvents_append, ih (by omega), effect, past.pc, past.sp, past.pool, past.dest, fillEvents]

end Crypto.BlsG1Add.ARM64
