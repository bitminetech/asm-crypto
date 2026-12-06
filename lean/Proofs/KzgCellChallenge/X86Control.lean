import Proofs.KzgCellChallenge.X86Domain
import Proofs.KzgCellChallenge.X86Replay
import Proofs.KzgFrMul.X86SignedLow

namespace Crypto.Kzg.CellChallenge.X86_64

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

open X86
open Crypto.Kzg.Challenge.X86_64 (move_q)
open Crypto.Kzg.FrMul.X86_64 (imul_low)

inductive Loop | commitments | records

def Loop.head : Loop → Nat
  | .commitments => 153
  | .records => 182

def Loop.stop : Loop → Nat
  | .commitments => 179
  | .records => 259

def Loop.tailSite : Loop → Nat
  | .commitments => 173
  | .records => 253

def Loop.limit : Loop → GPR
  | .commitments => .r13
  | .records => .r14

def Loop.guard (loop : Loop) : List Instr :=
  [⟨.bin .cmp .q (.reg .r15) (.reg loop.limit), 3⟩,
   ⟨.jcc .ae (BitVec.ofNat 64 (loop.stop - (loop.head + 5))), 2⟩]

def Loop.tailOps (loop : Loop) : List Instr :=
  [⟨.bin .add .q (.reg .r15) (.imm 1#64), 4⟩,
   ⟨.jmp (.rel (BitVec.ofInt 64 ((loop.head : Int) - (loop.tailSite : Int) - 6))), 2⟩]

def resetCode : List Instr := [⟨.bin .xor .d (.reg .r15) (.reg .r15), 3⟩]

theorem exact_control (image : Image) (loop : Loop) :
    [loop.head, loop.head + 3].mapM (decodeAt image) = some loop.guard ∧
      [loop.tailSite, loop.tailSite + 4].mapM (decodeAt image) = some loop.tailOps := by
  cases image <;> cases loop <;> decide +kernel

theorem exact_reset (image : Image) : decodeAt image 179 = resetCode.head? := by
  cases image <;> decide +kernel

def tableLoad (dst : GPR) : Instr :=
  ⟨.mov .q (.reg dst) (.mem {base := some .rsi, index := some .r15, scale := .s8}), 4⟩

def countLoad (n : Val) : Instr := ⟨.mov .d (.reg .rcx) (.imm n), 5⟩

def loadCommitment : List Instr := [loadQ .rsi .rbp 8 4, tableLoad .rsi, countLoad 48]

def writeIndex (cell : Bool) : List Instr :=
  [loadQ .rsi .rbp (if cell then 32 else 24) 4, tableLoad .rax,
   ⟨.bswap .q .rax, 3⟩, storeQ .rdi .rax (if cell then 8 else 0) (if cell then 4 else 3)]

def preparePayload : List Instr := [
  ⟨.bin .add .q (.reg .rdi) (.imm 16#64), 4⟩, ⟨.mov .q (.reg .rsi) (.reg .r15), 3⟩,
  ⟨.shift .shl .q (.reg .rsi) (.imm8 11), 4⟩,
  ⟨.bin .add .q (.reg .rsi) (.mem {base := some .rbp, disp := 40#64}), 4⟩,
  countLoad 2048]

def prepareProof : List Instr := [
  ⟨.imulr .q .rsi (.reg .r15) (some 48#64), 4⟩,
  ⟨.bin .add .q (.reg .rsi) (.mem {base := some .rbp, disp := 48#64}), 4⟩, countLoad 48]

theorem exact_record_fragments (image : Image) :
    [158, 162, 166].mapM (decodeAt image) = some loadCommitment ∧
    [187, 191, 195, 198].mapM (decodeAt image) = some (writeIndex false) ∧
    [201, 205, 209, 212].mapM (decodeAt image) = some (writeIndex true) ∧
    [216, 220, 223, 227, 231].mapM (decodeAt image) = some preparePayload ∧
    [238, 242, 246].mapM (decodeAt image) = some prepareProof := by
  cases image <;> decide +kernel

theorem table_load (s : Cpu) (dst : GPR) (live : s.ms = none) :
    step (tableLoad dst) s =
      {s with
        regs := s.regs.set dst (s.mem.readSize .q (s.regs.get .rsi + s.regs.get .r15 * 8#64))
        rip := s.rip + 4#64} := by
  rw [tableLoad, step_mov_reg_mem .q dst _ live rfl]
  simp [Cpu.readMem, Ea.addr, Ea.offset, Scale.toVal, Value.writeView_q]

theorem count_load (s : Cpu) (n : Val) (live : s.ms = none) :
    step (countLoad n) s = {s with regs := s.regs.set .rcx (Value.trunc .d n), rip := s.rip + 5#64} := by
  simp [countLoad, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.setRip, Cpu.setReg, Value.writeView, Value.trunc, Size.bits, BitVec.and_assoc]

def tableAddress (s : Cpu) (slot : Val) : Val := s.mem.readSize .q (s.regs.get .rbp + slot)
def tableEntry (s : Cpu) (slot : Val) : Val := tableAddress s slot + s.regs.get .r15 * 8#64
def indexedValue (s : Cpu) (slot : Val) : Val := s.mem.readSize .q (tableEntry s slot)

theorem commitment_arguments (s : Cpu) (live : s.ms = none) :
    run loadCommitment s =
      {s with
        regs := (s.regs.set .rsi (indexedValue s 8#64)).set .rcx 48#64
        rip := s.rip + 13#64} := by
  simp only [loadCommitment, run, List.foldl_cons, List.foldl_nil]
  simp (disch := exact live) only [load_effect, table_load, count_load]
  simp (config := {decide := true}) [indexedValue, tableEntry, tableAddress, Regs.get_set_same, Regs.get_set_ne,
    Value.trunc, Size.mask, Size.bits, BitVec.add_assoc]

theorem guard_effect (s : Cpu) (loop : Loop) (live : s.ms = none)
    (safe : canonical (s.rip + BitVec.ofNat 64 (loop.stop - loop.head)) = true) :
    let t := run loop.guard s
    t.rip = (if (s.regs.get loop.limit).toNat ≤ (s.regs.get .r15).toNat then
      s.rip + BitVec.ofNat 64 (loop.stop - loop.head) else s.rip + 5#64) ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.ms = none ∧ t.flags.df = s.flags.df := by
  cases loop <;>
    simp (config := {decide := true}) [Loop.guard, Loop.limit, Loop.head, Loop.stop, run, step, Cpu.stopped,
      live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.setRipChecked, Cpu.setRip, Cpu.setFlags,
      Cc.eval, Flags.sub, Flags.subCF, Flags.fromResult, Value.uval, Value.trunc_q, BitVec.add_assoc] at safe ⊢
  all_goals split <;> simp_all <;> omega

theorem add_imm_q (s : Cpu) (dst : GPR) (value : Val) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg dst) (.imm value), 4⟩ s = {s with
      regs := s.regs.set dst (s.regs.get dst + value)
      flags := Flags.add .q (s.regs.get dst) value s.flags
      rip := s.rip + 4#64} := by
  rw [Crypto.Poly1305.X86_64.step_add_operand _ _ _ _ live rfl]
  simp [Cpu.readOperand, Cpu.setFlags, Cpu.setReg, Cpu.setRip, Value.trunc_q, Value.writeView_q,
    Crypto.Poly1305.addWord_add]

theorem back_effect (s : Cpu) (loop : Loop) (live : s.ms = none)
    (safe : canonical (s.rip + BitVec.ofInt 64 ((loop.head : Int) - (loop.tailSite : Int))) = true) :
    let t := run loop.tailOps s
    t.rip = s.rip + BitVec.ofInt 64 ((loop.head : Int) - (loop.tailSite : Int)) ∧
      t.regs = s.regs.set .r15 (s.regs.get .r15 + 1#64) ∧ t.mem = s.mem ∧ t.ms = none ∧ t.flags.df = s.flags.df := by
  let offset := BitVec.ofInt 64 ((loop.head : Int) - (loop.tailSite : Int) - 6)
  let advanced := step ⟨.bin .add .q (.reg .r15) (.imm 1#64), 4⟩ s
  have effect := add_imm_q s .r15 1#64 live
  have edge : advanced.rip + 2#64 + offset =
      s.rip + BitVec.ofInt 64 ((loop.head : Int) - (loop.tailSite : Int)) := by
    change (step ⟨.bin .add .q (.reg .r15) (.imm 1#64), 4⟩ s).rip + _ + _ = _
    rw [effect, BitVec.add_assoc, BitVec.add_assoc]
    cases loop <;> rfl
  have ready : advanced.ms = none := by exact congrArg Cpu.ms effect |>.trans live
  have replay : run loop.tailOps s = step ⟨.jmp (.rel offset), 2⟩ advanced := by
    cases loop <;> rfl
  rw [replay]
  rw [step_jmp_rel _ ready (edge.symm ▸ safe), edge]
  simp [advanced, effect, Cpu.setRip, Flags.add, Flags.fromResult, live]

theorem reset_effect (s : Cpu) (live : s.ms = none) :
    let t := run resetCode s
    t.rip = s.rip + 3#64 ∧ t.regs = s.regs.set .r15 0#64 ∧ t.mem = s.mem ∧
      t.ms = none ∧ t.flags.df = s.flags.df := by
  simp only [resetCode, run, List.foldl_cons, List.foldl_nil]
  rw [step_xor_reg_reg _ _ _ live]
  simp [Cpu.getReg, Cpu.setFlags, Cpu.setRip, Cpu.setReg, Flags.logic, Flags.fromResult,
    Value.writeView, Value.trunc, live]

set_option maxRecDepth 8192 in
theorem payload_arguments (s : Cpu) (live : s.ms = none) :
    let t := run preparePayload s
    t.rip = s.rip + 20#64 ∧ t.regs.get .rsi = (s.regs.get .r15 <<< 11) + tableAddress s 40#64 ∧
      t.regs.get .rdi = s.regs.get .rdi + 16#64 ∧ t.regs.get .rcx = 2048#64 ∧
      t.mem = s.mem ∧ t.ms = none ∧ t.flags.df = s.flags.df := by
  simp only [preparePayload, run, List.foldl_cons, List.foldl_nil]
  rw [add_imm_q _ _ _ live, move_q _ _ _ _ (by exact live)]
  dsimp only
  rw [step_shift_reg_nonzero _ _ _ _ (by exact live) (by decide)]
  dsimp only
  rw [Crypto.Poly1305.X86_64.step_add_operand _ _ _ _ (by exact live) rfl]
  dsimp only
  rw [count_load _ _ (by exact live)]
  simp (config := {decide := true}) [tableAddress, Cpu.readOperand, Cpu.readMem, Cpu.getReg,
    Cpu.setReg, Cpu.setRip, Cpu.setFlags, Ea.addr, Ea.offset, Crypto.Poly1305.addWord_add,
    Value.uval, Value.trunc, Size.mask, Size.bits,
    Flags.add, Flags.fromResult, Flags.shiftCount, Value.writeView, Regs.get_set_same,
    Regs.get_set_ne, BitVec.add_assoc, live]
  have mask (x : BitVec 64) : x &&& 18446744073709551615#64 = x := by bv_decide
  simp only [mask, true_and]
  rfl

set_option maxRecDepth 8192 in
theorem proof_arguments (s : Cpu) (live : s.ms = none) :
    let t := run prepareProof s
    t.rip = s.rip + 13#64 ∧ t.regs.get .rsi = s.regs.get .r15 * 48#64 + tableAddress s 48#64 ∧
      t.regs.get .rdi = s.regs.get .rdi ∧ t.regs.get .rcx = 48#64 ∧ t.mem = s.mem ∧ t.ms = none ∧
      t.flags.df = s.flags.df := by
  simp only [prepareProof, run, List.foldl_cons, List.foldl_nil]
  rw [step_imulr _ _ _ _ live (by decide) rfl]
  simp (config := {decide := true}) [countLoad, tableAddress, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.readMem, Cpu.setFlags,
    Flags.addResult, Flags.add, Flags.fromResult, Flags.mulFlags, Value.writeView_q, Value.writeView, Value.trunc, Size.bits, Size.mask,
    Ea.addr, Ea.offset, Regs.get_set_same, Regs.get_set_ne, imul_low, BitVec.add_assoc]
  have mask (x : BitVec 64) : x &&& 18446744073709551615#64 = x := by bv_decide
  simp only [mask]

end Crypto.Kzg.CellChallenge.X86_64
