import Proofs.Poly1305.X86Emit
import Proofs.BlsFpNeg.X86StandardArithmetic
import Proofs.BlsAggregate.X86Gate
import Proofs.BlsAggregate.X86Args
set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 18000000

namespace Crypto.BlsAggregate.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (leaWord lea_word_effect)


open Crypto.Poly1305.X86_64 (step_add_operand execute_append)
open Crypto.BlsFpNeg.X86_64.Standard (step_sub_operand)

def advance : List Instr :=
  [⟨.bin .add .q (.reg .r12) (.imm 96),4⟩, ⟨.bin .sub .q (.reg .r13) (.imm 1),4⟩]
theorem iterate_bytes : iterate = advance ++ [⟨.jcc .ne (-53#64),2⟩] := by decide +kernel

theorem advance_effect (s : Cpu) (live : s.ms = none) :
    let t := execute advance s
    t.regs.get .r12 = s.regs.get .r12 + 96#64 ∧ t.regs.get .r13 = s.regs.get .r13 - 1#64 ∧
    t.regs.get .rbp = s.regs.get .rbp ∧ t.regs.get .r14 = s.regs.get .r14 ∧ t.regs.get .r15 = s.regs.get .r15 ∧
    t.mem = s.mem ∧ t.regs.get .rsp = s.regs.get .rsp ∧
    t.rip = s.rip + 8#64 ∧ t.ms = none ∧
    t.flags.zf = (s.regs.get .r13 - 1#64 == 0#64) := by
  simp only [advance,execute,List.foldl_cons,List.foldl_nil]
  rw [step_add_operand _ _ _ _ live rfl,step_sub_operand _ _ _ _ (by exact live) rfl]
  simp (config := {decide := true}) [Cpu.setFlags,Cpu.setReg,Cpu.setRip,Cpu.readOperand,Value.writeView,
    Regs.get_set_ne,Regs.get_set_same,Crypto.Poly1305.addWord_result,Crypto.Curve25519Sub.subWord,
    live,BitVec.add_assoc,Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero,Value.trunc,Size.mask]
  have mask (w : Val) : w &&& 18446744073709551615#64 = w := by bv_kernel
  rw [mask,mask]

theorem iterate_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + (-43#64)) = true) :
    let t := execute iterate s
    t.regs.get .r12 = s.regs.get .r12 + 96#64 ∧ t.regs.get .r13 = s.regs.get .r13 - 1#64 ∧
    t.regs.get .rbp = s.regs.get .rbp ∧ t.regs.get .r14 = s.regs.get .r14 ∧ t.regs.get .r15 = s.regs.get .r15 ∧
    t.mem = s.mem ∧ t.regs.get .rsp = s.regs.get .rsp ∧
    t.ms = none ∧ t.rip = s.rip + if s.regs.get .r13 - 1#64 = 0#64 then 10#64 else -43#64 := by
  obtain ⟨a,b,c,l,rgt,d,e,f,g,z⟩ := advance_effect s live
  have pc : (execute advance s).rip + 2#64 + (-53#64) = s.rip + (-43#64) := by
    rw [f,BitVec.add_assoc,BitVec.add_assoc];rfl
  rw [iterate_bytes,execute_append]
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ (X86.step ⟨.jcc .ne (-53#64),2⟩ (execute advance s)).rip = _
  simp only [show execute [⟨.jcc .ne (-53#64),2⟩] (execute advance s) =
    X86.step ⟨.jcc .ne (-53#64),2⟩ (execute advance s) from rfl]
  rw [step_jcc _ _ g (by intro _;rwa [pc])]
  refine ⟨a,b,c,l,rgt,d,e,g,?_⟩
  simp only [Cc.eval,z,f,BitVec.add_assoc]
  by_cases h : s.regs.get .r13 - 1#64 = 0#64 <;> simp [h]

#print axioms iterate_bytes
#print axioms advance_effect
#print axioms iterate_effect

end Crypto.BlsAggregate.X86_64
