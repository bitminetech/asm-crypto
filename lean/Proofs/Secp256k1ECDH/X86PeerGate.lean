import Proofs.Secp256k1ECDH.X86Start
namespace Crypto.Secp256k1.ECDH.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
set_option maxHeartbeats 1600000

structure Branch (s t : Cpu) : Prop where
  pc : t.rip = s.rip + if s.regs.get .rax = 0#64 then 9#64 else 260#64
  regs : t.regs = s.regs
  mem : t.mem = s.mem
  live : t.ms = none

def peerTested (s : Cpu) : Cpu :=
  {s with flags := Flags.logic .q (s.regs.get .rax) s.oracle.draw.1 s.flags
          oracle := s.oracle.draw.2
          rip := s.rip + 3#64}

theorem peer_test (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩ s = peerTested s := by
  simp [peerTested, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Operand.locked, Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,Value.trunc]
  congr 1
  bv_kernel

theorem branch (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 260#64) = true) :
    Branch s (execute peerGate s) := by
  have pc : (peerTested s).rip + 6#64 + 251#64 = s.rip + 260#64 := by
    simp only [peerTested,BitVec.add_assoc]; rfl
  simp only [peerGate,execute,List.foldl_cons,List.foldl_nil,peer_test _ live]
  rw [step_jcc _ _ (show (peerTested s).ms = none from live) (by intro _; rwa [pc])]
  have condition : Cc.ne.eval (peerTested s).flags = !(s.regs.get .rax == 0#64) := by
    simp [peerTested,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask]
    bv_kernel
  rw [condition]
  refine ⟨?_,rfl,rfl,live⟩
  change (if !(s.regs.get .rax == 0#64) then (peerTested s).rip + 6#64 + 251#64
    else (peerTested s).rip + 6#64) = _
  rw [pc]
  by_cases h : s.regs.get .rax = 0#64 <;> simp [h,peerTested,BitVec.add_assoc]

end Crypto.Secp256k1.ECDH.X86_64
