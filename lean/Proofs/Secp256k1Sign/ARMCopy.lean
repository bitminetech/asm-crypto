import Proofs.Secp256k1Sign.ARMPick
import Proofs.Secp256k1Sign.Copy

namespace Crypto.Secp256k1.Sign.ARM64
open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses addWithCarry64_sub addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm subImm)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Copy (dest source offset word written iterate)
open ECDH.ARM64 (run_append)

set_option maxRecDepth 22000
set_option maxHeartbeats 5500000

def copyStart : List Instr :=
  [addImm .x13 .sp 712, addImm .x14 .sp 128, .moveWide .W64 .MOVZ .x15 64 0]

def copyCode : List Instr :=
  [subImm .x15 .x15 8,
   .ldr .W64 .X64 false .x9 (.RegOffset .x13 .x15 .UXTX 0),
   .ldr .W64 .X64 false .x10 (.RegOffset .x14 .x15 .UXTX 0),
   .addSubImm .W64 .SUBS .xzr .x22 0 false,
   .condSelect .W64 .CSEL .x9 .x9 .x10 .NE,
   .str .X64 .x9 (.RegOffset .x14 .x15 .UXTX 0),
   .cbz .W64 true .x15 (-24#64)]

theorem copy_bytes (os) : span os 305 3 = copyStart ∧ span os 308 7 = copyCode := by
  cases os <;> decide +kernel

structure CopyStep (s t : State) (b : Bool) (i : Nat) : Prop where
  memory : t.mem = s.mem.write64 (dest s.sp i) (word s.mem s.sp b i)
  cursor : t.readReg64 .x15 = offset i
  pc : t.pc = s.pc + if i = 0 then 28#64 else 0#64
  stack : t.sp = s.sp
  live : t.status = s.status
  src : t.readReg64 .x13 = s.readReg64 .x13
  dst : t.readReg64 .x14 = s.readReg64 .x14
  saved : ∀ j : BitVec 5, 18#5 ≤ j → j < 31#5 → t.readReg64 (.gpr j) = s.readReg64 (.gpr j)

private theorem back (i : Nat) :
    (AddWithCarry64 (offset (i+1)) 18446744073709551607#64 true).1 = offset i := by
  rw [show 18446744073709551607#64 = ~~~(8#64) from rfl, addWithCarry64_sub]
  rw [offset,offset,Nat.mul_succ,BitVec.ofNat_add]
  bv_omega

private theorem selected (b : Bool) :
    (AddWithCarry64 (bit64 b) 18446744073709551615#64 true).2.z = !b := by
  cases b <;> decide +kernel

structure CanCopy (m : Memory) (sp : BitVec 64) (i : Nat) : Prop where
  src : m.canRead (source sp i) 8 = true
  dst : m.canRead (dest sp i) 8 = true
  write : m.canWrite (dest sp i) 8 = true

theorem copy_step (s : State) (i : Nat) (hi : i < 8) (b : Bool)
    (cursor : s.readReg64 .x15 = offset (i+1)) (flag : s.readReg64 .x22 = bit64 b)
    (src : s.readReg64 .x13 = s.sp + 712#64) (dst : s.readReg64 .x14 = s.sp + 128#64)
    (g : CanCopy s.mem s.sp i) : CopyStep s (runDecoded copyCode s) b i := by
  change s.regs.regs 15#5 = offset (i+1) at cursor
  change s.regs.regs 22#5 = bit64 b at flag
  change s.regs.regs 13#5 = s.sp + 712#64 at src
  change s.regs.regs 14#5 = s.sp + 128#64 at dst
  have zero : (offset i = 0#64) ↔ i = 0 := by
    simp only [offset, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 8 * i < 2^64)]
    omega
  obtain ⟨a,c,d⟩ := g
  simp only [source,dest,BitVec.add_assoc] at a c d
  constructor
  all_goals try
    intro j lo hi'
    have h31 : j ≠ 31#5 := by bv_omega
    have h9 : j ≠ 9#5 := by bv_omega
    have h10 : j ≠ 10#5 := by bv_omega
    have h15 : j ≠ 15#5 := by bv_omega
  all_goals simp (config := {decide := true}) [copyCode,subImm,runDecoded,execInstWithSvc,execLdr,execStr,
    execAddSubImm,execCondSelect,ConditionHolds,evalAddSub,evalAddrMode,extendVal,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,State.readReg,State.readReg64,State.writeReg,State.writeReg64,
    State.advancePC,State.setPC,State.setMem,State.setPState,RegFile.read,RegFile.write,Memory.readSized,
    Memory.writeSized,cursor,flag,src,dst,back,zero,selected,source,dest,word,BitVec.add_assoc,a,c,d]
  all_goals by_cases endLoop : i = 0 <;> simp (config := {decide := true}) [*]
  all_goals cases b <;> simp

theorem copy_step_public {s t : State} (i : Nat)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (x : s.readReg64 .x15 = offset (i+1)) (y : t.readReg64 .x15 = offset (i+1))
    (p : s.readReg64 .x13 = s.sp + 712#64) (q : t.readReg64 .x13 = t.sp + 712#64)
    (u : s.readReg64 .x14 = s.sp + 128#64) (v : t.readReg64 .x14 = t.sp + 128#64)
    (a : CanCopy s.mem s.sp i) (b : CanCopy t.mem t.sp i) :
    decodedEvents copyCode s = decodedEvents copyCode t := by
  obtain ⟨a0,a1,a2⟩ := a
  obtain ⟨b0,b1,b2⟩ := b
  simp (config := {decide := true}) [State.readReg64,RegFile.read,sp,source,dest,BitVec.add_assoc] at x y p q u v a0 a1 a2 b0 b1 b2
  simp (config := {decide := true}) [copyCode,subImm,decodedEvents,instructionObservation,dataAccesses,
    execInstWithSvc,execLdr,execStr,execAddSubImm,execCondSelect,evalAddSub,evalAddrMode,extendVal,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.advancePC,State.setPC,State.setMem,State.setPState,RegFile.read,RegFile.write,
    Memory.readSized,Memory.writeSized,pc,sp,x,y,p,q,u,v,back,BitVec.add_assoc,a0,a1,a2,b0,b1,b2]
  all_goals split <;> exact ⟨rfl,rfl⟩

end Crypto.Secp256k1.Sign.ARM64
