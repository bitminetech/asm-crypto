import Proofs.BlsEthAggregatePubkeys.X86Code

namespace Crypto.BlsEthAggregatePubkeys.X86_64
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
open X86
open Crypto.ChaCha20.X86_64 (execute)

theorem gate_bytes : gate =
    [⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩,⟨.jcc .ne 18#64,2⟩] := by decide +kernel

structure Branch (s t : Cpu) : Prop where
  pc : t.rip = s.rip + if s.regs.get .rax = 0#64 then 5#64 else 23#64
  regs : t.regs = s.regs
  mem : t.mem = s.mem
  live : t.ms = none

def keyTested (s : Cpu) : Cpu :=
  {s with flags := Flags.logic .q (s.regs.get .rax) s.oracle.draw.1 s.flags
          oracle := s.oracle.draw.2
          rip := s.rip + 3#64}

theorem key_test (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩ s = keyTested s := by
  simp [keyTested, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Operand.locked, Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,Value.trunc]
  congr 1
  bv_kernel

theorem branch (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 23#64) = true) :
    Branch s (execute gate s) := by
  have pc : (keyTested s).rip + 2#64 + 18#64 = s.rip + 23#64 := by
    simp only [keyTested,BitVec.add_assoc]; rfl
  simp only [gate_bytes,execute,List.foldl_cons,List.foldl_nil,key_test _ live]
  rw [step_jcc _ _ (show (keyTested s).ms = none from live) (by intro _; rwa [pc])]
  have condition : Cc.ne.eval (keyTested s).flags = !(s.regs.get .rax == 0#64) := by
    simp [keyTested,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask]
    bv_kernel
  rw [condition]
  refine ⟨?_,rfl,rfl,live⟩
  change (if !(s.regs.get .rax == 0#64) then (keyTested s).rip + 2#64 + 18#64
    else (keyTested s).rip + 2#64) = _
  rw [pc]
  by_cases h : s.regs.get .rax = 0#64 <;> simp [h,keyTested,BitVec.add_assoc]


end Crypto.BlsEthAggregatePubkeys.X86_64
