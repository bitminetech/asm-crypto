import Proofs.BlsFastAggregateVerifyCached.X86Guard
import Proofs.BlsFastAggregateVerifyCached.X86Linked

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64

open X86
open Crypto.BlsXmd.X86_64
open Crypto.HMACSHA256.X86_64 (rangeEvents localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)

def checkLeft : List Instr :=
  [⟨.bin .cmp .q (.mem {base := some .rsp,disp := 312#64}) (.imm 1#64),9⟩,⟨.jcc .be 66#64,2⟩]
def checkNext : List Instr :=
  [⟨.mov .q (.reg .rcx) (.mem {base := some .rbp}),4⟩,
   ⟨.bin .cmp .q (.reg .rcx) (.mem {base := some .r12,disp := 24#64}),5⟩,⟨.jcc .ae 55#64,2⟩]

theorem left_checked (fast : Bool) : checkFragment fast 296 checkLeft = true := by
  cases fast <;> decide +kernel

theorem next_checked (fast : Bool) : checkFragment fast 307 checkNext = true := by
  cases fast <;> decide +kernel

def remaining (s : Cpu) := s.mem.readSize .q (s.regs.get .rsp+312#64)
def tested (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q (remaining s) 1#64 s.flags
          rip := if (remaining s).toNat ≤ 1 then s.rip+77#64 else s.rip+11#64}

theorem cmpWord (s : Cpu) (base : GPR) (displacement val : Val) (len : Nat) (live : s.ms = none) :
    X86.step ⟨.bin .cmp .q (.mem {base := some base, disp := displacement}) (.imm val),len⟩ s =
      {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.get base + displacement)) val s.flags,
              rip := s.rip + BitVec.ofNat 64 len} := by
  simp [X86.step,Cpu.stopped,live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.setRip,
    Op.lockIllegal,Cpu.setFlags,Ea.addr,Ea.offset,Cpu.readMem,Value.trunc_q]

private theorem sub_one (x : Val) :
    x - 1#64 = 0#64 ↔ x.toNat = 1 := by
  constructor
  · intro h
    have e := congrArg BitVec.toNat h
    rw [BitVec.toNat_sub] at e
    have lt := x.isLt
    simp only [BitVec.toNat_ofNat,Nat.reducePow,Nat.reduceMod] at e lt
    omega
  · intro h
    rw [show x = 1#64 from BitVec.eq_of_toNat_eq h]
    rfl

theorem left_effect (s : Cpu) (live : s.ms = none) (can : canonical (s.rip+77#64) = true) :
    X86.run checkLeft s = tested s := by
  simp (disch := exact live) only [checkLeft,X86.run,List.foldl_cons,List.foldl_nil,cmpWord]
  rw [branch _ _ _ (by exact live) (by simpa [BitVec.add_assoc] using can)]
  simp (config := {decide := true}) [tested,remaining,Value.uval,Value.trunc_q,
    Value.isZero,Flags.sub,Flags.subCF,Flags.subResult,Flags.fromResult,Cc.eval,BitVec.add_assoc,sub_one]
  all_goals split <;> split <;> first | rfl | omega


theorem left_events (s : Cpu) (live : s.ms = none) :
    rangeEvents checkLeft s = record s.rip checkLeft [[rd (s.regs.get .rsp+312#64)],[]] := by
  simp (disch := exact live) only [checkLeft,rangeEvents,record,cmpWord]
  simp (config := {decide := true}) [rd,localAccesses,dataAccesses,operandAccess,Ea.addr,Ea.offset,Size.bytes]

def peekWord (s : Cpu) := s.mem.readSize .q (s.regs.get .rbp)
def peeked (s : Cpu) : Cpu :=
  {s with regs := s.regs.set .rcx (peekWord s)
          flags := Flags.sub .q (peekWord s) (limitWord s) s.flags
          rip := if (peekWord s).toNat < (limitWord s).toNat then s.rip+11#64 else s.rip+66#64}

theorem next_effect (s : Cpu) (live : s.ms = none) (can : canonical (s.rip+66#64) = true) :
    X86.run checkNext s = peeked s := by
  simp (disch := exact live) only [checkNext,X86.run,List.foldl_cons,List.foldl_nil,readQ,cmpRead]
  rw [branch _ _ _ (by exact live) (by simpa [BitVec.add_assoc] using can)]
  simp (config := {decide := true}) [peeked,peekWord,limitWord,Value.uval,Value.trunc_q,
    Regs.get_set_ne,BitVec.add_assoc]
  all_goals split <;> simp_all

theorem next_events (s : Cpu) (live : s.ms = none) :
    rangeEvents checkNext s = record s.rip checkNext [[rd (s.regs.get .rbp)],[rd (s.regs.get .r12+24#64)],[]] := by
  simp (disch := exact live) only [checkNext,rangeEvents,record,readQ,cmpRead]
  simp (config := {decide := true}) [rd,localAccesses,dataAccesses,operandAccess,Ea.addr,Ea.offset,
    Regs.get_set_ne,Size.bytes]

#print axioms left_checked
#print axioms next_checked
#print axioms cmpWord
#print axioms left_effect
#print axioms left_events
#print axioms next_effect
#print axioms next_events

end Crypto.BlsFastAggregateVerifyCached.X86_64
