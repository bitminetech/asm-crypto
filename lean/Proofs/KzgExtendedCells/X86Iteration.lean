import Proofs.KzgExtendedCells.X86Wrapper
import Proofs.KzgExtendedCells.X86Fragments

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
namespace Crypto.Kzg.ExtendedCells.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.FrInverse.X86_64 (framed framed_pc frame_effect)
open Crypto.Poly1305.X86_64 (execute_append move move_effect step_add_operand)

def stash (s : Cpu) : Cpu :=
  let u := s
  {u with
    regs := ((((u.regs.set .rbx (u.regs.get .rsi)).set .rbp (u.regs.get .rdx)).set .r12
      (u.regs.get .rcx)).set .rcx 0).set .rax 131072
    rip := s.rip + 16#64
    flags := Flags.logic .d 0 (u.oracle.bits u.oracle.cursor) u.flags
    oracle := {u.oracle with cursor := u.oracle.cursor + 1}}

theorem stash_effect (s : Cpu) (live : s.ms = none) : execute (enterCode.drop Crypto.Kzg.FrInverse.X86_64.inverseFrame.length) s = stash s := by
  simp only [enterCode,List.drop_left]
  simp only [execute,List.foldl_cons,List.foldl_nil]
  rw [move_effect _ .rbx _ (by exact live),move_effect _ .rbp _ (by exact live),move_effect _ .r12 _ (by exact live),
    step_xor_reg_reg _ _ _ (by exact live),step_mov_reg_imm _ _ _ (by exact live)]
  simp (config := {decide := true}) [stash,Regs.get_set_ne,BitVec.add_assoc]
  all_goals constructor <;> rfl


def saved (s : Cpu) := stash (framed s)

theorem enter_effect (s : Cpu) (live : s.ms = none) : execute enterCode s = saved s := by
  rw [enterCode,execute_append,frame_effect s live]
  exact stash_effect _ live

def padMem (s : Cpu) : Mem :=
  let n := s.regs.get .rax - 8
  (s.mem.writeSize .q (s.regs.get .rsi + n) (s.mem.readSize .q (s.regs.get .rdi + n))).writeSize .q
    (s.regs.get .rsi + n + 131072) (s.regs.get .rcx)

def paddedStep (s : Cpu) :=
  let n := s.regs.get .rax - 8
  {s with
    regs := (s.regs.set .rax n).set .rdx (s.mem.readSize .q (s.regs.get .rdi + n))
    mem := padMem s
    flags := Flags.sub .q (s.regs.get .rax) 8 s.flags
    rip := if n = 0 then s.rip + 22 else s.rip}

theorem pad_effect (s : Cpu) (live : s.ms = none) (target : canonical s.rip = true) :
    execute (padCode ++ [padBranch]) s = paddedStep s := by
  simp only [padCode,padBranch,execute,List.cons_append,List.nil_append,List.foldl_cons,List.foldl_nil]
  rw [step_sub_reg_imm _ _ _ live,step_mov_reg_mem _ _ _ (by exact live) rfl,
    step_mov_mem_reg _ _ .rdx (by exact live) rfl,step_mov_mem_reg _ _ _ (by exact live) rfl,
    step_jcc _ _ (by exact live) (fun _ => by
      change canonical (s.rip + 4#64 + 4#64 + 4#64 + 8#64 + 2#64 + (-22#64)) = true
      simpa [BitVec.add_assoc] using target)]
  simp (config := {decide := true}) [paddedStep,padMem,Regs.get_set_ne,BitVec.add_assoc,Cpu.getReg,
    Cc.eval,Flags.sub,Flags.fromResult,Flags.subResult,Value.trunc_q,Value.writeView_q,Ea.addr,Ea.offset,Scale.toVal,Value.isZero]

def advanced (s : Cpu) :=
  let n := s.regs.get .r13 - 1
  {s with
    regs := ((s.regs.set .rbx (s.regs.get .rbx + 32)).set .r12 (s.regs.get .r12 + 32)).set .r13 n
    flags := Flags.sub .q (s.regs.get .r13) 1 (Flags.add .q (s.regs.get .r12) 32
      (Flags.add .q (s.regs.get .rbx) 32 s.flags))
    rip := if n = 0 then s.rip + 14 else s.rip - 11}

theorem next_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip - 11) = true) :
    execute (nextEncode ++ [encodeBranch]) s = advanced s := by
  simp only [nextEncode,encodeBranch,execute,List.cons_append,List.nil_append,List.foldl_cons,List.foldl_nil]
  rw [step_add_operand _ _ _ _ live rfl,step_add_operand _ _ _ _ (by exact live) rfl,
    step_sub_reg_imm _ _ _ (by exact live),step_jcc _ _ (by exact live) (fun _ => by
      change canonical (s.rip + 4#64 + 4#64 + 4#64 + 2#64 + (-25#64)) = true
      simpa [BitVec.add_assoc,BitVec.sub_eq_add_neg] using target)]
  simp (config := {decide := true}) [advanced,Regs.get_set_ne,BitVec.add_assoc,Cpu.getReg,
    Cc.eval,Flags.sub,Flags.fromResult,Flags.subResult,Value.trunc_q,Value.writeView_q,
    Cpu.readOperand,Cpu.setFlags,Cpu.setReg,Cpu.setRip,Crypto.Poly1305.addWord_add,Value.isZero,BitVec.sub_eq_add_neg]

theorem init_effect (s : Cpu) (live : s.ms = none) : execute initEncode s =
    {s with regs := s.regs.set .r13 8192, rip := s.rip + 6} := by
  simp only [initEncode,execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_imm _ _ _ live]
  rfl

end Crypto.Kzg.ExtendedCells.X86_64
