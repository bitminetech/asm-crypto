import Proofs.BlsFp2Mul.ARMStackWide
import Proofs.HMACSHA256.ARM64Memory

namespace Crypto.BlsFp2Mul.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.Poly1305 (Word)

def atLane (s : Arm64.State) (start index : Nat) : Word := s.readReg64 (lane (start+index))

structure Stores (s t : Arm64.State) : Prop where
  regs : t.regs = s.regs
  stack : t.sp = s.sp
  status : t.status = s.status

set_option maxRecDepth 25000 in
set_option maxHeartbeats 25000000 in
theorem store_wide (s : Arm64.State) (off : Nat) (aligned : s.sp &&& 15#64 = 0#64)
    (grants : WriteWords s.mem (s.sp + BitVec.ofNat 64 off) 12) :
    let out := runDecoded (stackStoreWide off) s
    out.mem = writeWords s.mem (s.sp + BitVec.ofNat 64 off) (atLane s 0) 12 ∧ Stores s out := by
  have h0 := grants 0 (by decide)
  have h1 := grants 1 (by decide)
  have h2 := grants 2 (by decide)
  have h3 := grants 3 (by decide)
  have h4 := grants 4 (by decide)
  have h5 := grants 5 (by decide)
  have h6 := grants 6 (by decide)
  have h7 := grants 7 (by decide)
  have h8 := grants 8 (by decide)
  have h9 := grants 9 (by decide)
  have h10 := grants 10 (by decide)
  have h11 := grants 11 (by decide)
  simp [BitVec.add_assoc, Arm64.Reg.x0, Arm64.State.readReg64] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  refine ⟨?_, ⟨?_, ?_, ?_⟩⟩ <;>
    simp (config := {decide := true}) [stackStoreWide, atLane, lane, wideRegisters, indices,
      runDecoded, stp, writeWords, Arm64.execInstWithSvc, Arm64.execStp, Arm64.checkAddrSPAligned,
      Arm64.checkRegSPAligned, Arm64.State.spAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
      Arm64.Memory.writeSized, Arm64.State.setMem, Arm64.State.advancePC, Arm64.State.readReg64, BitVec.ofNat_add, BitVec.add_assoc, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
      Arm64.Reg.x0, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13,
      Arm64.Reg.x14, Arm64.Reg.x15, Arm64.Reg.x16, Arm64.Reg.x17, Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21, aligned]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 9000000 in
theorem store_reduced (s : Arm64.State) (off : Nat)
    (grants : WriteWords s.mem (s.readReg64 .x0 + BitVec.ofNat 64 off) 6) :
    let out := runDecoded (storeReduced off) s
    out.mem = writeWords s.mem (s.readReg64 .x0 + BitVec.ofNat 64 off) (atLane s 6) 6 ∧ Stores s out := by
  have h0 := grants 0 (by decide)
  have h1 := grants 1 (by decide)
  have h2 := grants 2 (by decide)
  have h3 := grants 3 (by decide)
  have h4 := grants 4 (by decide)
  have h5 := grants 5 (by decide)
  simp [BitVec.add_assoc, Arm64.Reg.x0, Arm64.State.readReg64] at h0 h1 h2 h3 h4 h5
  refine ⟨?_, ⟨?_, ?_, ?_⟩⟩ <;>
    simp (config := {decide := true}) [storeReduced, atLane, lane, wideRegisters, indices,
      runDecoded, stp, writeWords, Arm64.execInstWithSvc, Arm64.execStp, Arm64.checkAddrSPAligned,
      Arm64.checkRegSPAligned, Arm64.State.spAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
      Arm64.Memory.writeSized, Arm64.State.setMem, Arm64.State.advancePC, Arm64.State.readReg64, BitVec.ofNat_add, BitVec.add_assoc, h0, h1, h2, h3, h4, h5,
      Arm64.Reg.x0, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13,
      Arm64.Reg.x14, Arm64.Reg.x15, Arm64.Reg.x16, Arm64.Reg.x17, Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21]

end Crypto.BlsFp2Mul.ARM64
