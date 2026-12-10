import Proofs.BlsG1Double.ARMStandardSelectAll
import Proofs.HMACSHA256.ARM64FrameTrace

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

namespace Crypto.BlsG1Double.Standard.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append writeWords_canRead writeWords_canWrite)

def pairAccesses (write : Bool) (p : Word) : List DataAccess :=
  [⟨write,p,8⟩, ⟨write,p+8#64,8⟩]

def observation (pc sp : Word) (accesses : List DataAccess) : InstructionObservation :=
  ⟨pc, pc+4#64, sp, sp, accesses⟩

def pairEvents (pc sp source prepared dst : Word) : List InstructionObservation :=
  [observation pc sp (pairAccesses false source),
   observation (pc+4#64) sp (pairAccesses false prepared),
   observation (pc+8#64) sp [], observation (pc+12#64) sp [],
   observation (pc+16#64) sp (pairAccesses true dst)]

theorem pair_trace (s : State)
    (originLo : s.mem.canRead (original s) 8 = true)
    (originHi : s.mem.canRead (original s+8#64) 8 = true)
    (computedLo : s.mem.canRead (computed s) 8 = true)
    (computedHi : s.mem.canRead (computed s+8#64) 8 = true)
    (targetLo : s.mem.canWrite (target s) 8 = true)
    (targetHi : s.mem.canWrite (target s+8#64) 8 = true) :
    decodedEvents selectPair s = pairEvents s.pc s.sp (original s) (computed s) (target s) := by
  simp (config := {decide := true}) [original, computed, target, State.readReg64, Arm64.RegFile.read]
    at originLo originHi computedLo computedHi targetLo targetHi
  simp (config := {decide := true}) [selectPair, decodedEvents, pairEvents, observation,
    pairAccesses, instructionObservation, dataAccesses, original, computed, target, Arm64.execInstWithSvc,
    Arm64.execLdp, Arm64.execStp, Arm64.execCondSelect, Arm64.ConditionHolds, Arm64.evalAddrMode,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.MemWidth.bytes,
    State.writeReg, State.writeReg64, State.readReg, State.readReg64, State.advancePC, State.setMem,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Memory.readSized, Arm64.Memory.writeSized,
    originLo, originHi, computedLo, computedHi, targetLo, targetHi, BitVec.add_assoc]

def selectionEvents (pc sp source prepared dst : Word) : Nat → List InstructionObservation
  | 0 => []
  | n+1 => selectionEvents pc sp source prepared dst n ++
    pairEvents (pc+BitVec.ofNat 64 (20*n)) sp (source+BitVec.ofNat 64 (16*n))
      (prepared+BitVec.ofNat 64 (16*n)) (dst+BitVec.ofNat 64 (16*n))

theorem selection_trace (s : State) (rights : SelectionRights s) (n : Nat) (fits : n ≤ 9) :
    decodedEvents (pairs n) s = selectionEvents s.pc s.sp (original s) (computed s) (target s) n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    let a := runDecoded (pairs k) s
    have past : Selected s a k := selection s rights k (by omega)
    have lo : 2*k < 18 := by omega
    have hi : 2*k+1 < 18 := by omega
    have src (i : Fin 18) : a.mem.canRead (original s+BitVec.ofNat 64 (8*i.val)) 8 = true := by
      rw [past.memory, selectMemory]
      exact writeWords_canRead _ _ _ _ _ _ (rights.sourceRead i)
    have cmp (i : Fin 18) : a.mem.canRead (computed s+BitVec.ofNat 64 (8*i.val)) 8 = true := by
      rw [past.memory, selectMemory]
      exact writeWords_canRead _ _ _ _ _ _ (rights.computedRead i)
    have dst (i : Fin 18) : a.mem.canWrite (target s+BitVec.ofNat 64 (8*i.val)) 8 = true := by
      rw [past.memory, selectMemory, writeWords_canWrite]
      exact rights.outputWrite i
    have a1 := src ⟨2*k,lo⟩
    have a2 := src ⟨2*k+1,hi⟩
    have b1 := cmp ⟨2*k,lo⟩
    have b2 := cmp ⟨2*k+1,hi⟩
    have d1 := dst ⟨2*k,lo⟩
    have d2 := dst ⟨2*k+1,hi⟩
    have loOff : 8*(2*k) = 16*k := by omega
    have hiOff : 8*(2*k+1) = 16*k+8 := by omega
    simp only [loOff, hiOff, BitVec.ofNat_add, ← BitVec.add_assoc] at a1 a2 b1 b2 d1 d2
    have observations := pair_trace a (past.original.symm ▸ a1) (past.original.symm ▸ a2)
      (past.computed.symm ▸ b1) (past.computed.symm ▸ b2) (past.target.symm ▸ d1) (past.target.symm ▸ d2)
    rw [pairs, decodedEvents_append, ih (by omega)]
    change _ ++ decodedEvents selectPair a = _
    rw [observations, past.pc, past.sp, past.original, past.computed, past.target, selectionEvents]

end Crypto.BlsG1Double.Standard.ARM64
