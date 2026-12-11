import Proofs.SHA512Blocks.X86SeedUpdate
import Proofs.SHA512Blocks.X86OrdinaryTailTrace
import Proofs.ChaCha20.X86XorControl

namespace Crypto.SHA512Update.X86_64

open X86
open Crypto.SHA512Block.X86_64
open Crypto.SHA512Blocks.X86_64.Caller (skipRefill)
open Crypto.ChaCha20.X86_64 (below)
open Crypto.SHA512CallerRebindImage.X86_64 (update)

def refillSetup : List Instr :=
  [⟨.mov .d (.reg .rcx) (.imm 128#64), 5⟩,
    ⟨.bin .sub .q (.reg .rcx) (.reg .r13), 3⟩,
    ⟨.bin .cmp .q (.reg .r12) (.reg .rcx), 3⟩,
    ⟨.cmov .b .q .rcx (.reg .r12), 4⟩,
    ⟨.lea .q .rdi {base := some .rbx, index := some .r13, disp := 72#64}, 5⟩,
    ⟨.bin .add .q (.reg .r13) (.reg .rcx), 3⟩,
    ⟨.bin .sub .q (.reg .r12) (.reg .rcx), 3⟩]

def copyAmount (s : Cpu) : Val :=
  let room := 128#64 - s.regs.get .r13
  if (s.regs.get .r12).toNat < room.toNat then s.regs.get .r12 else room

structure RefillResult (s out : Cpu) : Prop where
  copy : out.regs.get .rcx = copyAmount s
  source : out.regs.get .rbp = s.regs.get .rbp
  dest : out.regs.get .rdi = s.regs.get .rbx + 72#64 + s.regs.get .r13
  context : out.regs.get .rbx = s.regs.get .rbx
  remaining : out.regs.get .r12 = s.regs.get .r12 - copyAmount s
  filled : out.regs.get .r13 = s.regs.get .r13 + copyAmount s
  memory : out.mem = s.mem
  stack : out.regs.get .rsp = s.regs.get .rsp
  cursor : out.rip = s.rip + 26#64
  live : out.ms = none

theorem refill_checked : ((update.drop 18).take 7).mapM seedDecode = some refillSetup := by decide +kernel

theorem descriptor_checked : ((update.drop 7).take 9).mapM seedDecode = some updateDescriptorCode := by decide +kernel

theorem refill_branch_checked : ((update.drop 16).take 2).mapM seedDecode = some skipRefill := by decide +kernel

private theorem load_limit (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .d (.reg .rcx) (.imm 128#64), 5⟩ s =
      {s with regs := s.regs.set .rcx 128#64, rip := s.rip + 5#64} := by
  rw [step_mov_reg_imm _ _ _ live]
  rfl

private theorem compare_room (s : Cpu) (live : s.ms = none) :
    run (refillSetup.take 3) s =
      {s with
        regs := s.regs.set .rcx (128#64 - s.regs.get .r13)
        rip := s.rip + 11#64
        flags := Flags.sub .q (s.regs.get .r12) (128#64 - s.regs.get .r13)
          (Flags.sub .q 128#64 (s.regs.get .r13) s.flags)} := by
  change step ⟨.bin .cmp .q (.reg .r12) (.reg .rcx), 3⟩
    (step ⟨.bin .sub .q (.reg .rcx) (.reg .r13), 3⟩
      (step ⟨.mov .d (.reg .rcx) (.imm 128#64), 5⟩ s)) = _
  rw [load_limit s live]
  rw [step_sub_reg_reg] <;> try exact live
  rw [step_cmp_reg_reg] <;> try exact live
  simp (config := {decide := true}) [Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Value.trunc_q, Value.writeView_q, Flags.subResult, Regs.get_set_ne, Regs.get_set_same,
    BitVec.add_assoc]

private theorem select_amount (s : Cpu) (live : s.ms = none) :
    run (refillSetup.take 4) s =
      {s with
        regs := s.regs.set .rcx (copyAmount s)
        rip := s.rip + 15#64
        flags := Flags.sub .q (s.regs.get .r12) (128#64 - s.regs.get .r13)
          (Flags.sub .q 128#64 (s.regs.get .r13) s.flags)} := by
  change step ⟨.cmov .b .q .rcx (.reg .r12), 4⟩ (run (refillSetup.take 3) s) = _
  rw [compare_room s live]
  have carry := below (s.regs.get .r12) (128#64 - s.regs.get .r13)
    (Flags.sub .q 128#64 (s.regs.get .r13) s.flags)
  by_cases small : (s.regs.get .r12).toNat < (128#64 - s.regs.get .r13).toNat <;>
    simp (config := {decide := true}) [step, Cpu.stopped, live, carry, copyAmount, small,
      Cpu.setReg, Cpu.setRip, Cpu.getReg, Cpu.readOperand, Value.writeView_q,
      Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem refill_effect (s : Cpu) (live : s.ms = none) : RefillResult s (run refillSetup s) := by
  have split : refillSetup.take 4 ++ refillSetup.drop 4 = refillSetup := by decide +kernel
  rw [← split]
  change RefillResult s (run (refillSetup.drop 4) (run (refillSetup.take 4) s))
  rw [select_amount s live]
  let selected := {s with
    regs := s.regs.set .rcx (copyAmount s)
    rip := s.rip + 15#64
    flags := Flags.sub .q (s.regs.get .r12) (128#64 - s.regs.get .r13)
      (Flags.sub .q 128#64 (s.regs.get .r13) s.flags)}
  change RefillResult s (step ⟨.bin .sub .q (.reg .r12) (.reg .rcx), 3⟩
    (step ⟨.bin .add .q (.reg .r13) (.reg .rcx), 3⟩
      (step ⟨.lea .q .rdi {base := some .rbx, index := some .r13, disp := 72#64}, 5⟩ selected)))
  rw [step_lea] <;> try first | exact live | rfl
  rw [step_add_reg_reg] <;> try exact live
  rw [step_sub_reg_reg] <;> try exact live
  constructor <;>
    simp (config := {decide := true}) [selected, Cpu.getReg, Value.writeView_q, Value.trunc_q,
      Ea.offset, Scale.toVal, Regs.get_set_ne, Regs.get_set_same, Flags.subResult, Flags.addResult,
      BitVec.add_assoc, live]
  ac_rfl

theorem refill_branch (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 94#64) = true) :
    let out := run skipRefill s
    out.rip = s.rip + (if s.regs.get .r13 = 0#64 then 94#64 else 5#64) ∧
      out.ms = none ∧ out.regs = s.regs ∧ out.mem = s.mem := by
  change let out := step ⟨.jcc .e 89#64, 2⟩ (step ⟨.bin .test .q (.reg .r13) (.reg .r13), 3⟩ s)
    out.rip = _ ∧ out.ms = none ∧ out.regs = s.regs ∧ out.mem = s.mem
  rw [step_test_reg_reg .q .r13 .r13 live,
    step_jcc _ _ (by exact live) (fun _ => by simpa only [BitVec.add_assoc] using target)]
  by_cases empty : s.regs.get .r13 = 0#64 <;>
    simp [Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, Cpu.getReg, Value.trunc_q,
      live, empty, BitVec.add_assoc]

open Crypto.SHA512Blocks.X86_64.Caller (TailCopyInput TailCopyPlacement
  copyDone_linkedReplayPublic_count)

theorem refill_copy_checked :
    ((update.drop 25).take 2).mapM seedDecode = some updateCopyTest ∧
      ((update.drop 27).take 6).mapM seedDecode = some (updateCopyData ++ [updateCopyJump]) := by decide +kernel

theorem refill_copy_matched {base a b s t}
    (total : Nat) (ps : TailCopyPlacement base a s total) (pt : TailCopyPlacement base b t total)
    (is : TailCopyInput s total) (it : TailCopyInput t total) (same : Crypto.SHA512Blocks.X86_64.Caller.SeedCopyPublicMatch s t) :
    ∃ code es, MachineSeedReplay seedDecode update base a s code es (copyTested (seedCopyPrefix s total)) ∧
      MachineSeedReplay seedDecode update base b t code es (copyTested (seedCopyPrefix t total)) :=
  let ⟨code, es, left, right, _⟩ := copyDone_linkedReplayPublic_count total ps pt is it same
  ⟨code, es, left, right⟩


private def countPrefix := updateDescriptorCode.take 8
private def countStore : Instr := ⟨.mov .q (.mem {base := some .rbx, disp := 64#64}) (.reg .rax), 4⟩

private theorem trimCount (u : Cpu) (live : u.ms = none) :
    step ⟨.bin .and .q (.reg .r13) (.imm 127#64), 4⟩ u =
      {u.undefBit.2 with
        regs := u.regs.set .r13 (u.regs.get .r13 &&& 127#64)
        rip := u.rip + 4#64
        flags := Flags.logic .q (u.regs.get .r13 &&& 127#64) u.undefBit.1 u.flags} := by
  simp [step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.setRip, Cpu.setReg, Cpu.setFlags, Cpu.getReg, Value.trunc_q, Value.writeView_q, Cpu.undefBit]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem countPrefix_effect (s : Cpu) (live : s.ms = none) :
    let t := run countPrefix s
    t.mem = s.mem ∧ t.ms = none ∧ t.regs.get .rbx = s.regs.get .rdi ∧
      t.regs.get .rax = updateCountWord s + updateLengthWord s := by
  have shape : countPrefix =
      [⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩,
        ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 8#64}), 4⟩,
        ⟨.mov .q (.reg .r12) (.mem {base := some .rsi, disp := 16#64}), 4⟩,
        ⟨.lea .q .rbp {base := some .rsi, index := some .rax}, 4⟩,
        ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 64#64}), 4⟩,
        ⟨.mov .q (.reg .r13) (.reg .rax), 3⟩,
        ⟨.bin .and .q (.reg .r13) (.imm 127#64), 4⟩, ⟨.bin .add .q (.reg .rax) (.reg .r12), 3⟩] := rfl
  rw [shape]
  simp only [run, List.foldl_cons, List.foldl_nil]
  rw [step_mov_reg_reg _ _ _ live]
  rw [step_mov_reg_mem .q .rax {base := some .rsi, disp := 8#64} (by exact live) rfl]
  rw [step_mov_reg_mem .q .r12 _ (by exact live) rfl]
  rw [step_lea] <;> try first | exact live | rfl
  rw [step_mov_reg_mem .q .rax _ (by exact live) rfl]
  rw [step_mov_reg_reg _ _ _ (by exact live)]
  rw [trimCount _ (by exact live)]
  rw [step_add_reg_reg _ _ _ (by exact live)]
  simp (config := {decide := true}) [updateCountWord, updateLengthWord, Cpu.getReg, Value.trunc_q,
    Value.writeView_q, Ea.addr, Ea.offset, Regs.get_set_ne, Regs.get_set_same, Flags.addResult, live]

private theorem countStore_effect (u : Cpu) (live : u.ms = none) :
    (step countStore u).mem = u.mem.writeSize .q (u.regs.get .rbx + 64#64) (u.regs.get .rax) := by
  simp [countStore, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset, Value.trunc_q]

theorem descriptor_count_memory (s : Cpu) (live : s.ms = none) :
    (run updateDescriptorCode s).mem =
      s.mem.writeSize .q (s.regs.get .rdi + 64#64) (updateCountWord s + updateLengthWord s) := by
  let u := run countPrefix s
  have front := countPrefix_effect s live
  change (step countStore u).mem = _
  rw [countStore_effect u front.2.1, front.1, front.2.2.1, front.2.2.2]

end Crypto.SHA512Update.X86_64
