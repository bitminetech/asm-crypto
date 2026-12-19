import Proofs.KzgTrustedSetupOfBytes.X86Code
import Proofs.BlsExpandMessageXmd.X86Gate

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000
namespace Crypto.Kzg.TrustedSetupOfBytes.X86_64

open X86
open Crypto.BlsXmd.X86_64

theorem long_branch (s : Cpu) (cc : Cc) (disp : Val) (live : s.ms = none)
    (valid : canonical (s.rip + 6#64 + disp) = true) :
    X86.step ⟨.jcc cc disp,6⟩ s =
      {s with rip := if cc.eval s.flags then s.rip + 6#64 + disp else s.rip + 6#64} := by
  cases h : cc.eval s.flags <;> simp [X86.step,Cpu.stopped,live,Cpu.setRipChecked,Cpu.setRip,h,valid]

theorem cmpMI (s : Cpu) (base : GPR) (src : Val) (displacement : Val) (len : Nat) (live : s.ms = none) :
    X86.step ⟨.bin .cmp .q (.mem {base := some base, disp := displacement}) (.imm src),len⟩ s =
      {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.get base + displacement)) src s.flags,
              rip := s.rip + BitVec.ofNat 64 len} := by
  simp [X86.step,Cpu.stopped,live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.setRip,
    Op.lockIllegal,Cpu.setFlags,Ea.addr,Ea.offset,Cpu.readMem,Value.trunc_q]


open Crypto.HMACSHA256.X86_64 (rangeEvents localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)

theorem cmp_zero (a b : Val) (f : Flags) :
    (Flags.sub .q a b f).zf = decide (a = b) := by
  apply Bool.eq_iff_iff.mpr
  simp [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, BitVec.sub_eq_iff_eq_add]

def firstOps : List Instr :=
  [⟨.bin .cmp .q (.mem {base := some .rbx, disp := 16#64}) (.imm 196608#64), 8⟩,
   ⟨.jcc .ne 241#64,6⟩]

theorem first_shape (adx : Bool) : ((code adx).drop 11).take 2 = firstOps := by
  cases adx <;> decide +kernel

def firstCount (s : Cpu) := s.mem.readSize .q (s.regs.get .rbx+16#64)
def firstTest (s : Cpu) :=
  {s with flags := Flags.sub .q (firstCount s) 196608#64 s.flags
          rip := if firstCount s = 196608#64 then s.rip+14#64 else s.rip+255#64}

theorem first_effect (s : Cpu) (live : s.ms = none) (can : canonical (s.rip+255#64) = true) :
    X86.run firstOps s = firstTest s := by
  simp (disch := exact live) only [firstOps,X86.run,List.foldl_cons,List.foldl_nil,cmpMI]
  rw [long_branch _ _ _ (by exact live) (by simpa [BitVec.add_assoc] using can)]
  simp (config := {decide := true}) [firstTest,firstCount,Cc.eval,cmp_zero,BitVec.add_assoc]

def firstLog (s : Cpu) :=
  record s.rip firstOps [[rd (s.regs.get .rbx+16#64)],[]]

theorem first_events (s : Cpu) (live : s.ms = none) :
    rangeEvents firstOps s = firstLog s := by
  simp (disch := exact live) only [firstLog,firstOps,rangeEvents,record,cmpMI]
  simp (config := {decide := true}) [rd,localAccesses,dataAccesses,operandAccess,Ea.addr,Ea.offset,Size.bytes]

def middleOps : List Instr :=
  [⟨.bin .cmp .q (.mem {base := some .rbp, disp := 16#64}) (.imm 196608#64), 8⟩,
   ⟨.jcc .ne 227#64,6⟩]

theorem middle_shape (adx : Bool) : ((code adx).drop 13).take 2 = middleOps := by
  cases adx <;> decide +kernel

def middleCount (s : Cpu) := s.mem.readSize .q (s.regs.get .rbp+16#64)
def middleTest (s : Cpu) :=
  {s with flags := Flags.sub .q (middleCount s) 196608#64 s.flags
          rip := if middleCount s = 196608#64 then s.rip+14#64 else s.rip+241#64}

theorem middle_effect (s : Cpu) (live : s.ms = none) (can : canonical (s.rip+241#64) = true) :
    X86.run middleOps s = middleTest s := by
  simp (disch := exact live) only [middleOps,X86.run,List.foldl_cons,List.foldl_nil,cmpMI]
  rw [long_branch _ _ _ (by exact live) (by simpa [BitVec.add_assoc] using can)]
  simp (config := {decide := true}) [middleTest,middleCount,Cc.eval,cmp_zero,BitVec.add_assoc]

def middleLog (s : Cpu) :=
  record s.rip middleOps [[rd (s.regs.get .rbp+16#64)],[]]

theorem middle_events (s : Cpu) (live : s.ms = none) :
    rangeEvents middleOps s = middleLog s := by
  simp (disch := exact live) only [middleLog,middleOps,rangeEvents,record,cmpMI]
  simp (config := {decide := true}) [rd,localAccesses,dataAccesses,operandAccess,Ea.addr,Ea.offset,Size.bytes]

def lastOps : List Instr :=
  [⟨.bin .cmp .q (.mem {base := some .r12, disp := 16#64}) (.imm 6240#64), 9⟩,
   ⟨.jcc .ne 212#64,6⟩]

theorem last_shape (adx : Bool) : ((code adx).drop 15).take 2 = lastOps := by
  cases adx <;> decide +kernel

def lastCount (s : Cpu) := s.mem.readSize .q (s.regs.get .r12+16#64)
def lastTest (s : Cpu) :=
  {s with flags := Flags.sub .q (lastCount s) 6240#64 s.flags
          rip := if lastCount s = 6240#64 then s.rip+15#64 else s.rip+227#64}

theorem last_effect (s : Cpu) (live : s.ms = none) (can : canonical (s.rip+227#64) = true) :
    X86.run lastOps s = lastTest s := by
  simp (disch := exact live) only [lastOps,X86.run,List.foldl_cons,List.foldl_nil,cmpMI]
  rw [long_branch _ _ _ (by exact live) (by simpa [BitVec.add_assoc] using can)]
  simp (config := {decide := true}) [lastTest,lastCount,Cc.eval,cmp_zero,BitVec.add_assoc]

def lastLog (s : Cpu) :=
  record s.rip lastOps [[rd (s.regs.get .r12+16#64)],[]]

theorem last_events (s : Cpu) (live : s.ms = none) :
    rangeEvents lastOps s = lastLog s := by
  simp (disch := exact live) only [lastLog,lastOps,rangeEvents,record,cmpMI]
  simp (config := {decide := true}) [rd,localAccesses,dataAccesses,operandAccess,Ea.addr,Ea.offset,Size.bytes]

#print axioms long_branch
#print axioms cmpMI
#print axioms cmp_zero
#print axioms first_shape
#print axioms first_effect
#print axioms first_events
#print axioms middle_shape
#print axioms middle_effect
#print axioms middle_events
#print axioms last_shape
#print axioms last_effect
#print axioms last_events

end Crypto.Kzg.TrustedSetupOfBytes.X86_64
