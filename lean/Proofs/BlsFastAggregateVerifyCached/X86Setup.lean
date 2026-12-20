import Proofs.BlsFastAggregateVerifyCached.X86Linked
import Proofs.BlsG1Neg.X86CopyLoop
import Proofs.BlsG1Mul.X86OneCopy
import Proofs.Poly1305.X86AeadEffects
import Proofs.BlsG1Add.X86StandardFillMemory

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append leaWord lea_word_effect)
open Crypto.BlsG1Neg.X86_64 (copySequence copy_sequence)
open Crypto.BlsG1Mul.Standard.X86_64 (copyOne)

open Crypto.BlsG1Add.Standard.X86_64 (clearEax fillZ)

def startX : List Instr :=
  [⟨.lea .q .rcx {ripRel := true, disp := 0x53d0#64},7⟩, leaWord .rdx .rsp 0 4]
def startY : List Instr :=
  [⟨.lea .q .rcx {ripRel := true, disp := 0x5397#64},7⟩, leaWord .rdx .rsp 48 5]
def startZ : List Instr := [leaWord .rcx .rsp 96 5,clearEax]
def initCode := startX ++ copyOne 6 ++ startY ++ copyOne 6 ++ startZ ++ fillZ 6


theorem init_checked (fast : Bool) : checkFragment fast 113 initCode = true := by
  cases fast <;> decide +kernel
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (leaWord)


open Crypto.Poly1305.X86_64 (addReg add_reg_effect lea_word_effect)
open Crypto.BlsG1Add.Standard.X86_64 (clearEax clear_register)

theorem first_start (s : Cpu) (live : s.ms = none) :
    let t := execute startX s
    t.regs.get .rcx = s.rip + 21463#64 ∧ t.regs.get .rdx = s.regs.get .rsp + 0#64 ∧
    t.mem = s.mem ∧ t.regs.get .rsp = s.regs.get .rsp ∧ t.rip = s.rip + 11#64 ∧
    t.ms = none ∧ t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r12 = s.regs.get .r12 ∧ t.regs.get .r13 = s.regs.get .r13 ∧ t.regs.get .rbx = s.regs.get .rbx := by
  simp (config := {decide := true}) [startX, leaWord, execute, step, Op.lockIllegal,
    Operand.locked, Cpu.stopped, live, Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset, Value.writeView_q,
    Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, fromReg, Scale.toVal]

theorem second_start (s : Cpu) (live : s.ms = none) :
    let t := execute startY s
    t.regs.get .rcx = s.rip + 21406#64 ∧ t.regs.get .rdx = s.regs.get .rsp + 48#64 ∧
    t.mem = s.mem ∧ t.regs.get .rsp = s.regs.get .rsp ∧ t.rip = s.rip + 12#64 ∧
    t.ms = none ∧ t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r12 = s.regs.get .r12 ∧ t.regs.get .r13 = s.regs.get .r13 ∧ t.regs.get .rbx = s.regs.get .rbx := by
  simp (config := {decide := true}) [startY, leaWord, execute, step, Op.lockIllegal,
    Operand.locked, Cpu.stopped, live, Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset, Value.writeView_q,
    Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, fromReg, Scale.toVal]

theorem clear_start (s : Cpu) (live : s.ms = none) :
    let t := execute startZ s
    t.regs.get .rcx = s.regs.get .rsp+96#64 ∧ t.regs.get .rax = 0#64 ∧
    t.regs.get .rsp = s.regs.get .rsp ∧ t.rip = s.rip+7#64 ∧ t.mem = s.mem ∧ t.ms = none ∧
    t.regs.get .rbp = s.regs.get .rbp ∧ t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧ t.regs.get .rbx = s.regs.get .rbx := by
  simp (config := {decide := true}) [startZ,execute,lea_word_effect,clearEax,clear_register,
    Regs.get_set_ne,Regs.get_set_same,live,BitVec.add_assoc]

#print axioms init_checked
#print axioms first_start
#print axioms second_start
#print axioms clear_start

end Crypto.BlsFastAggregateVerifyCached.X86_64
