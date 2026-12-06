import Proofs.BlsG1Add.ARMSelectorInfinity
import Proofs.HMACSHA256.ARM64FrameTrace

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 9000000

namespace Crypto.BlsG1Add.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canRead writeWords_canWrite)

private theorem read_after_store (m : Arm64.Memory) (a v p : Word) (n : Nat)
    (read : m.canRead p n = true) : (m.write64 a v).canRead p n = true := by
  simpa [writeWords] using writeWords_canRead m a (fun _ => v) 1 p n read

private theorem write_after_store (m : Arm64.Memory) (a v p : Word) (n : Nat) :
    (m.write64 a v).canWrite p n = m.canWrite p n := by
  simpa [writeWords] using writeWords_canWrite m a (fun _ => v) 1 p n

def copyTwo (m : Arm64.Memory) (dest x y : Word) : Arm64.Memory :=
  (m.write64 dest x).write64 (dest+8#64) y

def storeInfinityPair (m : Arm64.Memory) (dest x y : Word) : Arm64.Memory :=
  copyTwo (copyTwo (copyTwo m dest x y) (dest+48#64) x y) (dest+96#64) 0#64 0#64

def poolPtr (s : State) : Word := s.readReg64 .x11
def infinityDst (s : State) : Word := s.readReg64 .x12

structure InfinityPairEffect (s t : State) : Prop where
  memory : t.mem = storeInfinityPair s.mem (infinityDst s)
    (s.mem.read64 (poolPtr s)) (s.mem.read64 (poolPtr s + 8#64))
  pool : poolPtr t = poolPtr s+16#64
  dest : infinityDst t = infinityDst s+16#64
  sp : t.sp = s.sp
  pc : t.pc = s.pc+20#64
  live : t.status = s.status

theorem infinity_pair (s : State) (source : PairReads s.mem (poolPtr s))
    (x : PairWrites s.mem (infinityDst s)) (y : PairWrites s.mem (infinityDst s + 48#64))
    (z : PairWrites s.mem (infinityDst s + 96#64)) :
    InfinityPairEffect s (runDecoded materializePair s) := by
  rcases source with ⟨r₀, r₁⟩
  rcases x with ⟨x₀, x₁⟩
  rcases y with ⟨y₀, y₁⟩
  rcases z with ⟨z₀, z₁⟩
  simp (config := {decide := true}) [poolPtr, infinityDst, State.readReg64, Arm64.RegFile.read,
    BitVec.add_assoc] at r₀ r₁ x₀ x₁ y₀ y₁ z₀ z₁
  constructor <;>
    simp (config := {decide := true}) [materializePair, loadPair, storeInfinityPair, copyTwo, poolPtr,
      infinityDst, runDecoded, Crypto.Poly1305.ARM64.addImm, Arm64.execInstWithSvc, Arm64.execLdp,
      Arm64.execStp, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.evalAddrMode,
      Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
      State.writeReg, State.writeReg64, State.readReg, State.readReg64, State.advancePC,
      State.setMem, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Memory.readSized,
      Arm64.Memory.writeSized, addWithCarry64_add, BitVec.add_assoc, write_after_store,
      r₀, r₁, x₀, x₁, y₀, y₁, z₀, z₁]

end Crypto.BlsG1Add.ARM64
