import Proofs.KzgCellIndices.Decoded
import Proofs.ChaCha20.X86XorControl
import Proofs.HMACSHA256.X86Guard

namespace Crypto.KzgCellIndices.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute below)

def emptyTest : Instr := ⟨.bin .test .q (.reg .rsi) (.reg .rsi), 3⟩
def emptyJump : Instr := ⟨.jcc .e 19, 2⟩
def compareIndex : Instr := ⟨.bin .cmp .q (.mem {base := some .rdi}) (.imm 128), 7⟩
def invalidJump : Instr := ⟨.jcc .ae 16#64, 2⟩
def advanceInput : Instr := ⟨.bin .add .q (.reg .rdi) (.imm 8), 4⟩
def decrement : Instr := ⟨.bin .sub .q (.reg .rsi) (.imm 1), 4⟩
def repeatJump : Instr := ⟨.jcc .ne (-19#64), 2⟩
def returnCode (status : Val) : List Instr :=
  [⟨.mov .d (.reg .rax) (.imm status), 5⟩, ⟨.ret, 1⟩]

theorem instructions_named :
    code = [emptyTest, emptyJump, compareIndex, invalidJump, advanceInput, decrement, repeatJump] ++
      returnCode 0 ++ returnCode 16 := rfl

theorem compare_step (s : Cpu) (live : s.ms = none) :
    step compareIndex s = {s with
      flags := Flags.sub .q (s.mem.readSize .q (s.regs.get .rdi)) 128#64 s.flags
      rip := s.rip + 7#64} := by
  unfold compareIndex
  rw [step_cmp_mem_imm _ _ _ live rfl]
  simp [Ea.addr, Ea.offset, Value.trunc_q]

theorem compare_and_branch (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 25#64) = true) :
    let word := s.mem.readSize .q (s.regs.get .rdi)
    execute [compareIndex, invalidJump] s =
      {s with flags := Flags.sub .q word 128#64 s.flags
              rip := s.rip + if word.toNat < 128 then 9 else 25} := by
  let mid := step compareIndex s
  have middle : mid = {s with
      flags := Flags.sub .q (s.mem.readSize .q (s.regs.get .rdi)) 128#64 s.flags
      rip := s.rip + 7#64} := compare_step s live
  have midLive : mid.ms = none := by rw [middle]; exact live
  have fallthrough : mid.rip + 2#64 = s.rip + 9#64 := by rw [middle, BitVec.add_assoc]; rfl
  have jump : mid.rip + 2#64 + 16#64 = s.rip + 25#64 := by rw [fallthrough, BitVec.add_assoc]; rfl
  have flags : Cc.ae.eval mid.flags = !(decide ((s.mem.readSize .q (s.regs.get .rdi)).toNat < 128)) := by
    rw [middle]
    change Bool.not (Cc.b.eval (Flags.sub .q (s.mem.readSize .q (s.regs.get .rdi)) 128#64 s.flags)) = _
    rw [below]
    rfl
  change step invalidJump mid = _
  unfold invalidJump
  rw [step_jcc _ _ midLive (fun _ => by rwa [jump]), flags, jump, fallthrough]
  rw [middle]
  by_cases valid : (s.mem.readSize .q (s.regs.get .rdi)).toNat < 128 <;> simp [valid]

theorem empty_branch (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 24#64) = true) :
    let out := execute [emptyTest, emptyJump] s
    out.regs = s.regs ∧ out.mem = s.mem ∧ out.ms = none ∧
    out.rip = s.rip + (if s.regs.get .rsi = 0#64 then 24 else 5) := by
  simp only [execute, emptyTest, emptyJump, List.foldl_cons, List.foldl_nil]
  rw [step_test_reg_reg .q .rsi .rsi live]
  rw [step_jcc _ _ (by exact live) (fun _ => by
    change canonical (s.rip + 3#64 + 2#64 + 19#64) = true
    simpa only [BitVec.add_assoc] using target)]
  by_cases empty : s.regs.get .rsi = 0#64 <;>
    simp [Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, Cpu.getReg, Value.trunc_q,
      live, empty, BitVec.add_assoc]

end Crypto.KzgCellIndices.X86_64
