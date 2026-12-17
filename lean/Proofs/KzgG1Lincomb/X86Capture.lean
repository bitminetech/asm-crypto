import Proofs.KzgG1Lincomb.X86Exit

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.X86_64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)


structure Context where
  entry : Cpu
  n : Nat
  size : Nat
  adx : Bool
  auth : Crypto.Baseline.Authority

abbrev Context.frame (c : Context) := layoutAt c.entry
abbrev Context.req (c : Context) := request c.entry c.n c.size
abbrev Context.base (c : Context) := c.entry.rip
def captured (c : Context) := execute (setup c.adx) c.entry
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.Poly1305.X86_64 (callerEnter caller_enter_execution entered_caller_state execute_append)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
def pointers := (setupOps false).drop 7
theorem capture_bytes (adx : Bool) : setup adx = callerEnter 40#64 4 ++ pointers := by
  cases adx <;> decide +kernel
def entryEvents (c : Context) := parentTrace (setup c.adx) c.entry

open Crypto.Poly1305.X86_64 (step_add_operand)
set_option maxHeartbeats 10000000

theorem pointer_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 613#64) = true) :
    let t := execute pointers s
    t.ms = none ∧
    t.mem = s.mem ∧
    t.rip = s.rip + (if s.mem.readSize .q (s.regs.get .rcx) < (s.mem.readSize .q (s.regs.get .rdx) <<< 5) + 37160#64 then 613#64 else 49#64) ∧
    t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .rbx = s.regs.get .r8 ∧
    t.regs.get .rbp = s.regs.get .rdi ∧
    t.regs.get .r12 = s.mem.readSize .q (s.regs.get .rdx) ∧
    t.regs.get .r13 = s.regs.get .rcx + 8#64 ∧
    t.regs.get .r14 = s.regs.get .rcx + (8#64 + (s.mem.readSize .q (s.regs.get .rdx) <<< 5)) ∧
    t.regs.get .rsi = s.regs.get .rsi ∧
    t.regs.get .rax = 1#64 := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [pointers,setupOps,List.drop_succ_cons,List.drop_zero,execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_reg .q .rbx _ (by exact live),
    step_mov_reg_reg .q .rbp _ (by exact live),
    step_mov_reg_mem .q .r12 _ (by exact live) rfl,
    step_lea .q .r13 _ (by exact live) rfl,
    step_mov_reg_reg .q .r9 _ (by exact live),
    step_shift_reg_nonzero .shl .q _ _ (by exact live) (by decide),
    step_lea .q .r14 _ (by exact live) rfl,
    step_add_operand _ .r9 _ _ (by exact live) (by decide),
    step_mov_reg_mem .q .r10 _ (by exact live) rfl,
    step_mov_reg_imm .d .rax _ (by exact live),
    step_cmp_reg_reg _ _ _ (by exact live)]
  simp (config := {decide := true}) [live,full,Crypto.Poly1305.ARM64.word_add_result,
    Value.trunc_q,Value.writeView_q,Cpu.getReg,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.readMem,
    Cpu.setFlags,Cpu.setRip,Regs.get_set_same,Regs.get_set_ne,Cc.eval,Value.isZero,Flags.sub,Flags.subCF,
    Value.uval,BitVec.lt_def,BitVec.add_assoc,Flags.logic,Flags.fromResult,Flags.shiftCount,
    Flags.addResult,Value.trunc,Value.writeView,Size.mask,Ea.addr,Scale.toVal,Ea.offset,fromReg,
    target,step,Cpu.setRipChecked,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.writeMem]
  <;> split <;> simp_all

#print axioms pointer_effect
end Crypto.Kzg.G1Lincomb.X86_64
