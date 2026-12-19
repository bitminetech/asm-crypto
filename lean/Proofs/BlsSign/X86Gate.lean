import Proofs.BlsSign.X86Capture
import Proofs.BlsExpandMessageXmd.X86Gate

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000
namespace Crypto.BlsSign.X86_64

open X86
open Crypto.BlsXmd.X86_64

def gate : List Instr :=
  [⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 16#64}), 4⟩,
   ⟨.bin .add .q (.reg .rax) (.imm 8192#64), 6⟩,
   ⟨.bin .cmp .q (.mem {base := some .r12}) (.reg .rax), 4⟩,
   ⟨.jcc .b 90#64, 2⟩]

theorem gate_shape (adx : Bool) : ((code adx).drop 16).take 4 = gate := by
  cases adx <;> decide +kernel

def needed (s : Cpu) :=
  s.mem.readSize .q (s.regs.get .rbp+16#64) + 8192#64

def capacity (s : Cpu) := s.mem.readSize .q (s.regs.get .r12)

def afterGate (s : Cpu) : Cpu :=
  let a := s.mem.readSize .q (s.regs.get .rbp+16#64)
  let f := Flags.add .q a 8192#64 s.flags
  {s with regs := (s.regs.set .rax a).set .rax (needed s)
          flags := Flags.sub .q (capacity s) (needed s) f
          rip := if (capacity s).toNat < (needed s).toNat then s.rip+106#64 else s.rip+16#64}

theorem short_branch (s : Cpu) (cc : Cc) (disp : Val) (live : s.ms = none)
    (valid : canonical (s.rip + 2#64 + disp) = true) :
    X86.step ⟨.jcc cc disp,2⟩ s =
      {s with rip := if cc.eval s.flags then s.rip + 2#64 + disp else s.rip + 2#64} := by
  cases h : cc.eval s.flags <;> simp [X86.step,Cpu.stopped,live,Cpu.setRipChecked,Cpu.setRip,h,valid]

theorem gate_effect (s : Cpu) (live : s.ms = none) (can : canonical (s.rip+106#64) = true) :
    X86.run gate s = afterGate s := by
  simp (disch := exact live) only [gate,X86.run,List.foldl_cons,List.foldl_nil,readQ,addRI,cmpMR]
  rw [short_branch _ _ _ (by exact live) (by simpa [BitVec.add_assoc] using can)]
  simp (config := {decide := true}) [afterGate,capacity,needed,Value.uval,Value.trunc_q,
    Regs.get_set_ne,BitVec.add_assoc]

open Crypto.HMACSHA256.X86_64 (rangeEvents localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)

theorem gate_events (s : Cpu) (live : s.ms = none) :
    rangeEvents gate s = record s.rip gate
      [[rd (s.regs.get .rbp+16#64)],[],[rd (s.regs.get .r12)],[]] := by
  simp (disch := exact live) only [gate,rangeEvents,record,readQ,addRI,cmpMR]
  simp (config := {decide := true}) [rd,localAccesses,dataAccesses,operandAccess,Ea.addr,Ea.offset,
    Regs.get_set_ne,Size.bytes]

#print axioms gate_shape
#print axioms short_branch
#print axioms gate_effect
#print axioms gate_events

end Crypto.BlsSign.X86_64
