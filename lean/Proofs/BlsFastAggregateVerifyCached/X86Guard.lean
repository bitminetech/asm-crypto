import Proofs.BlsFastAggregateVerifyCached.X86Gate

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64

open X86
open Crypto.BlsXmd.X86_64

def guardCode : List Instr :=
  [⟨.mov .q (.reg .rax) (.mem {base := some .rbp}),4⟩,
   ⟨.bin .add .q (.reg .rbp) (.imm 8#64),4⟩,
   ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .r12,disp := 24#64}),5⟩,
   ⟨.jcc .ae 710#64,6⟩]

theorem guard_shape (fast : Bool) : ((code fast).drop 67).take 4 = guardCode := by
  cases fast <;> decide +kernel

def indexWord (s : Cpu) := s.mem.readSize .q (s.regs.get .rbp)
def limitWord (s : Cpu) := s.mem.readSize .q (s.regs.get .r12 + 24#64)
def guarded (s : Cpu) : Cpu :=
  let f := Flags.add .q (s.regs.get .rbp) 8#64 s.flags
  {s with regs := (s.regs.set .rax (indexWord s)).set .rbp (s.regs.get .rbp+8#64)
          flags := Flags.sub .q (indexWord s) (limitWord s) f
          rip := if (indexWord s).toNat < (limitWord s).toNat then s.rip+19#64 else s.rip+729#64}

theorem cmpRead (s : Cpu) (src base : GPR) (displacement : Val) (len : Nat) (live : s.ms = none) :
    X86.step ⟨.bin .cmp .q (.reg src) (.mem {base := some base, disp := displacement}),len⟩ s =
      {s with flags := Flags.sub .q (s.regs.get src) (s.mem.readSize .q (s.regs.get base + displacement)) s.flags,
              rip := s.rip + BitVec.ofNat 64 len} := by
  simp [X86.step,Cpu.stopped,live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.setRip,
    Op.lockIllegal,Cpu.setFlags,Cpu.getReg,Ea.addr,Ea.offset,Cpu.readMem,Value.trunc_q]

theorem guard_effect (s : Cpu) (live : s.ms = none) (can : canonical (s.rip+729#64) = true) :
    X86.run guardCode s = guarded s := by
  simp (disch := exact live) only [guardCode,X86.run,List.foldl_cons,List.foldl_nil,readQ,addRI,cmpRead]
  rw [near_branch _ _ _ (by exact live) (by simpa [BitVec.add_assoc] using can)]
  simp (config := {decide := true}) [guarded,indexWord,limitWord,Value.uval,Value.trunc_q,
    Regs.get_set_ne,BitVec.add_assoc]
  all_goals split <;> simp_all

open Crypto.HMACSHA256.X86_64 (rangeEvents localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)

def guardRows (s : Cpu) := [[rd (s.regs.get .rbp)],[],[rd (s.regs.get .r12+24#64)],[]]

theorem guard_events (s : Cpu) (live : s.ms = none) :
    rangeEvents guardCode s = record s.rip guardCode (guardRows s) := by
  simp (disch := exact live) only [guardCode,guardRows,rangeEvents,record,readQ,addRI,cmpRead]
  simp (config := {decide := true}) [rd,localAccesses,dataAccesses,operandAccess,Ea.addr,Ea.offset,
    Regs.get_set_ne,Size.bytes]

#print axioms guard_shape
#print axioms cmpRead
#print axioms guard_effect
#print axioms guard_events

end Crypto.BlsFastAggregateVerifyCached.X86_64
