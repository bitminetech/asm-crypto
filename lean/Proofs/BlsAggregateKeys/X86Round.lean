import Proofs.BlsAggregateKeys.X86Transfer
import Proofs.BlsAggregateKeys.X86Iterate

set_option maxRecDepth 18000
set_option maxHeartbeats 4200000

namespace Crypto.BlsAggregateKeys.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.BlsFpNeg.X86_64.Standard (step_sub_operand)

def lowered (s : Cpu) := step ⟨.bin .sub .q (.reg .rcx) (.imm 1),4⟩ s

theorem lowered_effect (s : Cpu) (live : s.ms = none) :
    let t := lowered s
    t.regs = s.regs.set .rcx (s.regs.get .rcx - 1#64) ∧ t.mem = s.mem ∧
    t.rip = s.rip + 4#64 ∧ t.ms = none ∧ t.flags.zf = (s.regs.get .rcx - 1#64 == 0#64) := by
  rw [lowered,step_sub_operand _ _ _ _ live rfl]
  simp (config := {decide := true}) [Cpu.setFlags,Cpu.setReg,Cpu.setRip,Cpu.readOperand,Value.writeView,
    Crypto.Curve25519Sub.subWord,live,Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero,Value.trunc,Size.mask]
  have mask (w : Val) : w &&& 18446744073709551615#64 = w := by bv_kernel
  simp only [mask]

theorem count_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip - 13#64) = true) :
    let t := execute countBack s
    t.regs = s.regs.set .rcx (s.regs.get .rcx - 1#64) ∧ t.mem = s.mem ∧ t.ms = none ∧
    t.rip = (if s.regs.get .rcx = 1#64 then s.rip + 6#64 else s.rip - 13#64) := by
  obtain ⟨a,b,f,g,z⟩ := lowered_effect s live
  have pc : (lowered s).rip + 2#64 + (-19#64) = s.rip - 13#64 := by
    rw [f];bv_omega
  rw [show execute countBack s = step ⟨.jcc .ne (-19#64),2⟩ (lowered s) from rfl,
    step_jcc _ _ g (by intro _;rwa [pc])]
  refine ⟨a,b,g,?_⟩
  simp only [Cc.eval,z,pc,f,BitVec.add_assoc]
  have z (x : Val) : x - 1#64 = 0#64 ↔ x = 1#64 := by bv_omega
  simp [z]
  <;> split <;> bv_omega

theorem repeat_effect (s : Cpu) (live : s.ms = none) (target : canonical s.rip = true) :
    let t := execute repeatWord s
    t.regs.get .rcx = s.regs.get .rcx - 1#64 ∧ t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .rbp = s.regs.get .rbp ∧ t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧
    t.mem = s.mem.writeSize .q (address s (-8)) (s.mem.readSize .q (address s 280)) ∧
    t.rip = (if s.regs.get .rcx = 1#64 then s.rip + 19#64 else s.rip) ∧ t.ms = none := by
  obtain ⟨a,b,c,d,e,m,p,l⟩ := word_step s live
  obtain ⟨regs,mem,ok,pc⟩ := count_effect (execute transfer s) l
    (by rwa [p,BitVec.add_sub_cancel])
  rw [repeatWord,execute_append]
  simp (config := {decide := true}) [regs,mem,ok,pc,a,b,c,d,e,m,p,Regs.get_set_same,
    Regs.get_set_ne,BitVec.add_assoc,BitVec.add_sub_cancel]

end Crypto.BlsAggregateKeys.X86_64
