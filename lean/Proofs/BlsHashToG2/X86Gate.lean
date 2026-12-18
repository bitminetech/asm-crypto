import Proofs.BlsHashToG2.X86Capture
import Proofs.BlsExpandMessageXmd.X86Gate

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000
namespace Crypto.BlsHashToG2.X86_64

open X86
open Crypto.BlsXmd.X86_64

def gate : List Instr :=
  [⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 16#64}), 4⟩,
   ⟨.bin .add .q (.reg .rax) (.mem {base := some .rbp, disp := 16#64}), 4⟩,
   ⟨.bin .add .q (.reg .rax) (.imm 4096#64), 6⟩,
   ⟨.bin .cmp .q (.mem {base := some .r12}) (.reg .rax), 4⟩,
   ⟨.jcc .b 256#64, 6⟩]

theorem gate_shape (adx : Bool) : ((code adx).drop 11).take 5 = gate := by
  cases adx <;> decide +kernel

def needed (s : Cpu) :=
  s.mem.readSize .q (s.regs.get .rbx+16#64) + s.mem.readSize .q (s.regs.get .rbp+16#64) + 4096#64

def capacity (s : Cpu) := s.mem.readSize .q (s.regs.get .r12)

def afterGate (s : Cpu) : Cpu :=
  let a := s.mem.readSize .q (s.regs.get .rbx+16#64)
  let b := s.mem.readSize .q (s.regs.get .rbp+16#64)
  let f := Flags.add .q (a+b) 4096#64 (Flags.add .q a b s.flags)
  {s with regs := ((s.regs.set .rax a).set .rax (a+b)).set .rax (needed s)
          flags := Flags.sub .q (capacity s) (needed s) f
          rip := if (capacity s).toNat < (needed s).toNat then s.rip+280#64 else s.rip+24#64}

theorem long_branch (s : Cpu) (cc : Cc) (disp : Val) (live : s.ms = none)
    (valid : canonical (s.rip + 6#64 + disp) = true) :
    X86.step ⟨.jcc cc disp,6⟩ s =
      {s with rip := if cc.eval s.flags then s.rip + 6#64 + disp else s.rip + 6#64} := by
  cases h : cc.eval s.flags <;> simp [X86.step,Cpu.stopped,live,Cpu.setRipChecked,Cpu.setRip,h,valid]

theorem gate_effect (s : Cpu) (live : s.ms = none) (can : canonical (s.rip+280#64) = true) :
    X86.run gate s = afterGate s := by
  simp (disch := exact live) only [gate,X86.run,List.foldl_cons,List.foldl_nil,readQ,addRM,addRI,cmpMR]
  rw [long_branch _ _ _ (by exact live) (by simpa [BitVec.add_assoc] using can)]
  simp (config := {decide := true}) [afterGate,capacity,needed,Value.uval,Value.trunc_q,
    Regs.get_set_ne,BitVec.add_assoc]

open Crypto.HMACSHA256.X86_64 (rangeEvents localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)

theorem gate_events (s : Cpu) (live : s.ms = none) :
    rangeEvents gate s = record s.rip gate
      [[rd (s.regs.get .rbx+16#64)],[rd (s.regs.get .rbp+16#64)],[],[rd (s.regs.get .r12)],[]] := by
  simp (disch := exact live) only [gate,rangeEvents,record,readQ,addRM,addRI,cmpMR]
  simp (config := {decide := true}) [rd,localAccesses,dataAccesses,operandAccess,Ea.addr,Ea.offset,
    Regs.get_set_ne,Size.bytes]

#print axioms gate_shape
#print axioms long_branch
#print axioms gate_effect
#print axioms gate_events

end Crypto.BlsHashToG2.X86_64
