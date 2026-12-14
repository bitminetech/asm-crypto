import Proofs.Secp256k1ModPow.ARMCode
import Proofs.HMACSHA256.ARM64Frame

namespace Crypto.Secp256k1.ModPow.ARM64

open Crypto.ARM64.Imported
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs wordAt writeLimbs)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.X25519.Mul.ARM64 (mov movz)

private theorem run_append (a b : List Arm64.Instr) (s : Arm64.State) :
    runDecoded (a ++ b) s = runDecoded b (runDecoded a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons op tail ih => exact ih _

private theorem read_after_temporary (s : Arm64.State) (r : Arm64.Reg) (v : BitVec 64)
    (different : r ≠ .x13) : (s.writeReg64 .x13 v).readReg64 r = s.readReg64 r := by
  cases r with
  | sp => rfl
  | xzr => rfl
  | gpr i =>
    have distinct : i ≠ 13#5 := fun eq => different (congrArg Arm64.Reg.gpr eq)
    by_cases zero : i = 31#5
    · subst i; rfl
    · simp [Arm64.Reg.x13, reg_write_gpr, zero, distinct]

private theorem address_effect (s : Arm64.State) (dst src : Arm64.Reg) (offset : BitVec 12) :
    runDecoded [address dst src offset] s =
      (s.writeReg64 dst (s.readReg64 src + offset.zeroExtend 64)).advancePC := by
  change (s.writeReg64 dst (Arm64.AddWithCarry64 (s.readReg64 src) (offset.zeroExtend 64) false).1).advancePC = _
  rw [addWithCarry64_add]

def addresses (dst src : Arm64.Reg) (outOff inOff : BitVec 12) (s : Arm64.State) : Arm64.State :=
  let a := (s.writeReg64 .x13 (s.readReg64 src + inOff.zeroExtend 64)).advancePC
  (a.writeReg64 .x14 (s.readReg64 dst + outOff.zeroExtend 64)).advancePC

private theorem address_prefix (dst src : Arm64.Reg) (outOff inOff : BitVec 12)
    (s : Arm64.State) (kept : dst ≠ .x13) :
    runDecoded [address .x13 src inOff, address .x14 dst outOff] s = addresses dst src outOff inOff s := by
  rw [show [address .x13 src inOff, address .x14 dst outOff] =
    [address .x13 src inOff] ++ [address .x14 dst outOff] from rfl, run_append, address_effect, address_effect]
  simp only [addresses, reg_advance, read_after_temporary _ _ _ kept]

private def transferCode : List Arm64.Instr :=
  [.ldp .W64 false .x9 .x10 (.Offset .x13 0), .ldp .W64 false .x11 .x12 (.Offset .x13 16),
   .stp .W64 .x9 .x10 (.Offset .x14 0), .stp .W64 .x11 .x12 (.Offset .x14 16)]

private def transferState (s : Arm64.State) : Arm64.State :=
  let w := readLimbs s.mem (s.readReg64 .x13)
  let regs := (((s.writeReg64 .x9 w.low).writeReg64 .x10 w.midLow).writeReg64 .x11 w.midHigh).writeReg64 .x12 w.high
  (regs.setMem (writeLimbs s.mem (s.readReg64 .x14) w)).setPC (s.pc + 16#64)

@[local simp] theorem read_set_memory (s : Arm64.State) (m : Arm64.Memory) (r : Arm64.Reg) :
    (s.setMem m).readReg64 r = s.readReg64 r := by cases r <;> rfl

@[local simp] theorem memory_set_memory (s : Arm64.State) (m : Arm64.Memory) :
    (s.setMem m).mem = m := rfl

@[local simp] theorem pc_set_memory (s : Arm64.State) (m : Arm64.Memory) :
    (s.setMem m).pc = s.pc := rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem transfer_effect (s : Arm64.State)
    (read : ReadBlock s.mem (s.readReg64 .x13)) (write : WriteBlock s.mem (s.readReg64 .x14)) :
    runDecoded transferCode s = transferState s := by
  simp (config := {decide := true}) [transferCode, transferState, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLdp, Arm64.execStp, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned,
    Arm64.evalAddrMode, Arm64.Memory.readSized, Arm64.Memory.writeSized, Arm64.State.readReg, Arm64.State.writeReg,
    reg_advance, pc_advance,
    Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x14,
    readLimbs, writeLimbs, writeWords, wordAt, BitVec.add_assoc,
    read.first, read.second, read.third, read.fourth, write.first, write.second, write.third, write.fourth]
  simp [Arm64.State.advancePC, Arm64.State.setMem, Arm64.State.setPC, Arm64.State.writeReg64, BitVec.add_assoc]

structure Copied (s out : Arm64.State) (dst src : Arm64.Reg) (outOff inOff : BitVec 12) : Prop where
  memory : out.mem = writeLimbs s.mem (s.readReg64 dst + outOff.zeroExtend 64)
    (readLimbs s.mem (s.readReg64 src + inOff.zeroExtend 64))
  stack : out.sp = s.sp
  pc : out.pc = s.pc + 24#64
  status : out.status = s.status
  saved : ∀ i : Fin 13, out.readReg64 (.gpr (BitVec.ofNat 5 (18 + i.val))) =
    s.readReg64 (.gpr (BitVec.ofNat 5 (18 + i.val)))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem copy_effect (s : Arm64.State) (dst src : Arm64.Reg) (outOff inOff : BitVec 12) (kept : dst ≠ .x13)
    (read : ReadBlock s.mem (s.readReg64 src + inOff.zeroExtend 64))
    (write : WriteBlock s.mem (s.readReg64 dst + outOff.zeroExtend 64)) :
    Copied s (runDecoded (copyWords dst src outOff inOff) s) dst src outOff inOff := by
  have shape : copyWords dst src outOff inOff = [address .x13 src inOff, address .x14 dst outOff] ++ transferCode := rfl
  rw [shape, run_append, address_prefix _ _ _ _ _ kept]
  let a := addresses dst src outOff inOff s
  have aIn : a.readReg64 .x13 = s.readReg64 src + inOff.zeroExtend 64 := by
    simp (config := {decide := true}) [a, addresses, Arm64.Reg.x13, Arm64.Reg.x14]
  have aOut : a.readReg64 .x14 = s.readReg64 dst + outOff.zeroExtend 64 := by
    simp (config := {decide := true}) [a, addresses, Arm64.Reg.x14]
  have aMem : a.mem = s.mem := rfl
  change Copied s (runDecoded transferCode a) dst src outOff inOff
  rw [transfer_effect a (by rwa [aMem, aIn]) (by rwa [aMem, aOut])]
  constructor
  · change writeLimbs a.mem (a.readReg64 .x14) (readLimbs a.mem (a.readReg64 .x13)) = _
    rw [aMem, aIn, aOut]
  · rfl
  · change s.pc + 4#64 + 4#64 + 16#64 = s.pc + 24#64
    simp only [BitVec.add_assoc]
    rfl
  · rfl
  · intro i
    let r := BitVec.ofNat 5 (18 + i.val)
    have neq (j : Fin 6) : r ≠ BitVec.ofNat 5 (9 + j.val) := by
      have checked : ∀ (i : Fin 13) (j : Fin 6), BitVec.ofNat 5 (18 + i.val) ≠ BitVec.ofNat 5 (9 + j.val) := by decide +kernel
      exact checked i j
    have n9 : r ≠ 9#5 := neq ⟨0, by decide⟩
    have n10 : r ≠ 10#5 := neq ⟨1, by decide⟩
    have n11 : r ≠ 11#5 := neq ⟨2, by decide⟩
    have n12 : r ≠ 12#5 := neq ⟨3, by decide⟩
    have n13 : r ≠ 13#5 := neq ⟨4, by decide⟩
    have n14 : r ≠ 14#5 := neq ⟨5, by decide⟩
    have nz : r ≠ 31#5 := by
      have checked : ∀ i : Fin 13, BitVec.ofNat 5 (18 + i.val) ≠ 31#5 := by decide +kernel
      exact checked i
    change (transferState a).readReg64 (.gpr r) = _
    change ((((a.writeReg64 .x9 _).writeReg64 .x10 _).writeReg64 .x11 _).writeReg64 .x12 _).readReg64
      (.gpr r) = s.readReg64 (.gpr r)
    rw [show Arm64.Reg.x12 = .gpr 12#5 by rfl, show Arm64.Reg.x11 = .gpr 11#5 by rfl,
      show Arm64.Reg.x10 = .gpr 10#5 by rfl, show Arm64.Reg.x9 = .gpr 9#5 by rfl]
    simp (config := {decide := true}) only [reg_write_gpr, nz, n9, n10, n11, n12, if_false]
    change (addresses dst src outOff inOff s).readReg64 (.gpr r) = _
    simp (config := {decide := true}) only [addresses, reg_advance, Arm64.Reg.x13, Arm64.Reg.x14, reg_write_gpr,
      nz, n13, n14, if_false]

end Crypto.Secp256k1.ModPow.ARM64
