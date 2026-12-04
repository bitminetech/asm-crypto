import Proofs.X25519Cswap.ARM64Code
import Proofs.X25519Cswap.Mask
import Proofs.AES128CTR.ARM64Registers
import Proofs.HMACSHA256.ARM64Memory

namespace Crypto.X25519Cswap.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved decoded_register_frame)

def pairAddress (s : Arm64.State) (r : Arm64.Reg) (offset : BitVec 64) : BitVec 64 :=
  s.readReg64 r + offset

def pairValue (mem : Arm64.Memory) (base : BitVec 64) (i : Nat) : BitVec 64 :=
  mem.read64 (base + BitVec.ofNat 64 (8 * i))

def pairMemory (s : Arm64.State) (offset : BitVec 64) (swap : Bool) : Arm64.Memory :=
  let a := pairAddress s .x0 offset
  let b := pairAddress s .x1 offset
  let x := pairValue s.mem a
  let y := pairValue s.mem b
  writeWords (writeWords s.mem a (fun i => if swap then y i else x i) 2) b
    (fun i => if swap then x i else y i) 2

structure PairAccess (s : Arm64.State) (offset : BitVec 64) : Prop where
  leftRead : ∀ i : Fin 2, s.mem.canRead (pairAddress s .x0 offset + BitVec.ofNat 64 (8 * i.val)) 8 = true
  rightRead : ∀ i : Fin 2, s.mem.canRead (pairAddress s .x1 offset + BitVec.ofNat 64 (8 * i.val)) 8 = true
  leftWrite : ∀ i : Fin 2, s.mem.canWrite (pairAddress s .x0 offset + BitVec.ofNat 64 (8 * i.val)) 8 = true
  rightWrite : ∀ i : Fin 2, s.mem.canWrite (pairAddress s .x1 offset + BitVec.ofNat 64 (8 * i.val)) 8 = true

structure PairResult (s : Arm64.State) (offset : BitVec 64) (swap : Bool) (out : Arm64.State) : Prop where
  memory : out.mem = pairMemory s offset swap
  left : out.readReg64 .x0 = s.readReg64 .x0
  right : out.readReg64 .x1 = s.readReg64 .x1
  mask : out.readReg64 .x2 = s.readReg64 .x2
  status : out.status = s.status
  stack : out.sp = s.sp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem swapPair_effect (s : Arm64.State) (offset : BitVec 64) (swap : Bool)
    (access : PairAccess s offset) (mask : s.readReg64 .x2 = maskWord swap) :
    PairResult s offset swap (runDecoded (swapPair offset) s) := by
  have ar0 := access.leftRead 0; have ar1 := access.leftRead 1
  have br0 := access.rightRead 0; have br1 := access.rightRead 1
  have aw0 := access.leftWrite 0; have aw1 := access.leftWrite 1
  have bw0 := access.rightWrite 0; have bw1 := access.rightWrite 1
  simp [pairAddress, Arm64.State.readReg64, Arm64.RegFile.read]
    at ar0 ar1 br0 br1 aw0 aw1 bw0 bw1
  simp [Arm64.State.readReg64, Arm64.RegFile.read] at mask
  constructor <;>
    simp (config := {decide := true}) [swapPair, xorRegister, maskRegister, runDecoded,
      Arm64.execInstWithSvc, Arm64.execLdp, Arm64.execStp, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
      Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned, Arm64.evalAddrMode,
      Arm64.Memory.readSized, Arm64.Memory.writeSized, Arm64.State.advancePC, Arm64.State.setMem,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.readReg, Arm64.State.readReg64, Arm64.RegFile.write,
      Arm64.RegFile.read, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x4,
      Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.x8,
      pairMemory, pairAddress, pairValue, writeWords, ar0, ar1, br0, br1, aw0, aw1, bw0, bw1,
      mask, masked_left, masked_right]

end Crypto.X25519Cswap.ARM64
