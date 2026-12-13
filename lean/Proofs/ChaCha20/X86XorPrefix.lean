import Proofs.ChaCha20.X86XorPath
import Proofs.ChaCha20.X86BlockTrace

namespace Crypto.ChaCha20.X86_64

open X86
open Crypto.Baseline

def xorCounterAddress (s : Cpu) : Val := s.regs.get .rdx
def xorCountAddress (s : Cpu) : Val := s.regs.get .r8

def xorBufferState (s : Cpu) : Cpu :=
  let counter := ((s.mem.readSize .d (xorCounterAddress s)).setWidth 32).setWidth 64
  let count := s.mem.readSize .q (xorCountAddress s)
  {s with regs := (((s.regs.set .rdx counter).set .r10 count).set .r8 (s.regs.get .r9)).set .r9 count
          rip := s.rip + 11#64}

private theorem input_load (s : Cpu) (d r : GPR) (size : Size) (len : Nat) (live : s.ms = none) :
    step ⟨.mov size (.reg d) (.mem {base := some r}), len⟩ s =
      {s with
        regs := s.regs.set d (Value.writeView size (s.regs.get d)
          (s.mem.readSize size (s.regs.get r)))
        rip := s.rip + BitVec.ofNat 64 len} := by
  simp [step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip,
    Cpu.readMem, Cpu.writeOperand, Ea.addr, Ea.offset, Scale.toVal, wellFormed2, Operand.isMem]

private theorem narrow_load (old value : Val) :
    Value.writeView .d old value = (value.setWidth 32).setWidth 64 := by
  simp only [Value.writeView, Value.trunc, Size.mask]
  bv_kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem xor_prefix_effect (s : Cpu) (live : s.ms = none) :
    execute xorPrefix s = xorBufferState s := by
  simp only [xorPrefix, execute, List.foldl_cons, List.foldl_nil]
  simp (disch := exact live) only [input_load, narrow_load, Value.writeView_q, move_q]
  simp only [xorBufferState, xorCounterAddress, xorCountAddress, Regs.get_set_ne, Regs.get_set_same,
    show GPR.r8 ≠ GPR.rdx by decide, show GPR.r9 ≠ GPR.r10 by decide, show GPR.r9 ≠ GPR.rdx by decide,
    show GPR.r10 ≠ GPR.r8 by decide, BitVec.ofNat_eq_ofNat, BitVec.add_assoc]
  rfl

theorem xor_prefix_path (base : Val) (s : Cpu) (pc : s.rip = atByte base xorOffset)
    (live : s.ms = none) : LinkedPath base s xorPrefix (xorBufferState s) := by
  rw [← xor_prefix_effect _ live]
  apply linked_fragment (off := xorOffset) (by decide +kernel) pc
  rw [xor_prefix_effect _ live]
  exact live

end Crypto.ChaCha20.X86_64

namespace Crypto.ChaCha20.X86_64

open X86
open Crypto.Baseline
open Crypto.X86_64 (Event)

def xorPrefixEvents (s : Cpu) : List Event :=
  [(s.rip, ⟨.mov .d (.reg .rdx) (.mem {base := some .rdx}), 2⟩, [⟨false, xorCounterAddress s, 4⟩]),
   (s.rip + 2#64, ⟨.mov .q (.reg .r10) (.mem {base := some .r8}), 3⟩, [⟨false, xorCountAddress s, 8⟩]),
   (s.rip + 5#64, move .r8 .r9, []), (s.rip + 8#64, move .r9 .r10, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem xor_prefix_events (s : Cpu) (live : s.ms = none) :
    observations xorPrefix s = xorPrefixEvents s := by
  simp (config := {decide := true}) [xorPrefix, xorPrefixEvents, xorCounterAddress, xorCountAddress,
    observations, accessed, accessForms, Crypto.X86_64.accessForms, Instr.op, Crypto.X86_64.form, Crypto.X86_64.AccessForm.eval,
    step, move, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip,
    Cpu.readMem, Cpu.writeOperand, Value.trunc, Value.writeView, Ea.addr, Ea.offset, Scale.toVal,
    wellFormed2, Operand.isMem, Regs.get_set_ne, Regs.get_set_same, Size.mask, Size.bits, BitVec.add_assoc]

end Crypto.ChaCha20.X86_64
