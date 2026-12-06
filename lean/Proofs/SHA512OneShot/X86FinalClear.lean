import Proofs.SHA512OneShot.X86FinalizeControl
import Proofs.SHA512OneShot.X86ZeroPad

namespace Crypto.SHA512OneShot.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.ChaCha20.X86_64 (below)

def extraBlockCall : Instr := ⟨.call (.rel 183#64), 5⟩
def clearIndex : Instr := ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩
def clearWordBody : List Instr :=
  [⟨.mov .q bufferIndex (.imm 0#64), 8⟩, ⟨.bin .add .q (.reg .rcx) (.imm 8#64), 4⟩,
    ⟨.bin .cmp .q (.reg .rcx) (.imm 112#64), 4⟩]
def clearBranch : Instr := ⟨.jcc .b (-18#64), 2⟩
def clearWord := clearWordBody ++ [clearBranch]

set_option maxRecDepth 8192 in
theorem clear_decodes :
    ((finalImage.drop 23).take 4).mapM seedDecode = some (finalCompressArgs ++ [extraBlockCall]) ∧
    ((finalImage.drop 27).take 5).mapM seedDecode = some (clearIndex :: clearWord) := by decide +kernel

structure ClearWordView (s out : Cpu) (i : Fin 14) : Prop where
  memory : out.mem = s.mem.writeSize .q (s.regs.get .r12 + BitVec.ofNat 64 (8 * i.val)) 0#64
  cursor : out.rip = s.rip + (if i.val + 1 = 14 then 18#64 else 0#64)
  index : out.regs.get .rcx = BitVec.ofNat 64 (8 * (i.val + 1))
  regs : ∀ r : GPR, r ≠ .rcx → out.regs.get r = s.regs.get r
  live : out.ms = none

private theorem appendRun (front back : List Instr) (s : Cpu) :
    run (front ++ back) s = run back (run front s) := by simp [run, List.foldl_append]

private def clearStore : Instr := ⟨.mov .q bufferIndex (.imm 0#64), 8⟩
private def nextWord : Instr := ⟨.bin .add .q (.reg .rcx) (.imm 8#64), 4⟩
private def testClear : Instr := ⟨.bin .cmp .q (.reg .rcx) (.imm 112#64), 4⟩

private theorem clearStore_effect (s : Cpu) (live : s.ms = none) :
    step clearStore s = {s with
      mem := s.mem.writeSize .q (s.regs.get .r12 + s.regs.get .rcx) 0#64
      rip := s.rip + 8#64} := by
  simp (config := {decide := true}) [clearStore, step, Cpu.stopped, live, bufferIndex, Cpu.readOperand,
    Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset, Scale.toVal, Value.trunc_q]

private theorem nextWord_effect (s : Cpu) (live : s.ms = none) :
    step nextWord s = {s with
      regs := s.regs.set .rcx (s.regs.get .rcx + 8#64)
      flags := Flags.add .q (s.regs.get .rcx) 8#64 s.flags
      rip := s.rip + 4#64} := by
  simp [nextWord, step, Cpu.stopped, live, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand,
    Cpu.setReg, Cpu.setFlags, Cpu.setRip, Value.writeView_q, Flags.addResult, wellFormed2,
    Operand.isMem, Value.trunc_q]

private theorem testClear_effect (s : Cpu) (live : s.ms = none) :
    step testClear s = {s with flags := Flags.sub .q (s.regs.get .rcx) 112#64 s.flags, rip := s.rip + 4#64} := by
  unfold testClear
  rw [step_cmp_reg_imm _ _ _ live]
  simp [Cpu.getReg, Value.trunc_q]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2200000 in
theorem clearWord_effect (s : Cpu) (i : Fin 14) (live : s.ms = none)
    (index : s.regs.get .rcx = BitVec.ofNat 64 (8 * i.val)) (loop : canonical s.rip = true) :
    ClearWordView s (run clearWord s) i := by
  let mid := run clearWordBody s
  have add : BitVec.ofNat 64 (8 * i.val) + 8#64 = BitVec.ofNat 64 (8 * (i.val + 1)) := by
    rw [Nat.mul_succ, BitVec.ofNat_add]
  have effect : mid.regs = s.regs.set .rcx (BitVec.ofNat 64 (8 * (i.val + 1))) ∧
      mid.mem = s.mem.writeSize .q (s.regs.get .r12 + BitVec.ofNat 64 (8 * i.val)) 0#64 ∧
      mid.rip = s.rip + 16#64 ∧ mid.ms = none ∧
      Cc.b.eval mid.flags = decide ((BitVec.ofNat 64 (8 * (i.val + 1))).toNat < 112) := by
    let saved := step clearStore s
    let advanced := step nextWord saved
    have stored := clearStore_effect s live
    have storedLive : saved.ms = none := by rw [show saved = _ from stored]; exact live
    have added := nextWord_effect saved storedLive
    have addedLive : advanced.ms = none := by rw [show advanced = _ from added]; exact storedLive
    have splitCode : mid = step testClear advanced := rfl
    rw [splitCode, testClear_effect _ addedLive, show advanced = _ from added, show saved = _ from stored]
    simp [index, add, live, Regs.get_set_same, BitVec.add_assoc, Value.uval, Value.trunc_q]
  have guard : ∀ k : Fin 14, ((BitVec.ofNat 64 (8 * (k.val + 1))).toNat < 112) ↔ k.val + 1 ≠ 14 :=
    by decide +kernel
  have branch : Cc.b.eval mid.flags = decide (i.val + 1 ≠ 14) := by
    rw [effect.2.2.2.2]
    by_cases last : i.val + 1 = 14
    · have exhausted := fun h => (guard i).mp h last
      exact (decide_eq_false exhausted).trans (decide_eq_false (not_not_intro last)).symm
    · exact (decide_eq_true ((guard i).mpr last)).trans (decide_eq_true last).symm
  have pos : mid.rip + 2#64 + (-18#64) = s.rip := by
    rw [effect.2.2.1]
    simp [BitVec.add_assoc]
  rw [clearWord, appendRun]
  have exactStep : run [clearBranch] mid = step ⟨.jcc .b (-18#64), 2⟩ mid := rfl
  rw [exactStep]
  rw [step_jcc _ _ effect.2.2.2.1 (fun _ => by rwa [pos]), branch]
  by_cases last : i.val + 1 = 14 <;>
    constructor <;> simp [last, pos, effect.1, effect.2.1, effect.2.2.1, effect.2.2.2.1,
      Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc]
  all_goals intro r other; exact Regs.get_set_ne _ _ _ _ (Ne.symm other)

def clearPrefix (s : Cpu) : Nat → Cpu
  | 0 => s
  | n + 1 => run clearWord (clearPrefix s n)

def clearMemory (m : Mem) (base : Val) : Nat → Mem
  | 0 => m
  | n + 1 => (clearMemory m base n).writeSize .q (base + BitVec.ofNat 64 (8 * n)) 0#64

structure ClearPrefixView (s out : Cpu) (n : Nat) : Prop where
  memory : out.mem = clearMemory s.mem (s.regs.get .r12) n
  cursor : out.rip = s.rip + (if n = 14 then 18#64 else 0#64)
  index : out.regs.get .rcx = BitVec.ofNat 64 (8 * n)
  regs : ∀ r : GPR, r ≠ .rcx → out.regs.get r = s.regs.get r
  live : out.ms = none

set_option maxRecDepth 8192 in
theorem clearPrefix_effect (s : Cpu) (index : s.regs.get .rcx = 0#64)
    (live : s.ms = none) (canonicalPC : canonical s.rip = true) (n : Nat) (fit : n ≤ 14) :
    ClearPrefixView s (clearPrefix s n) n := by
  induction n with
  | zero => exact ⟨rfl, by simp [clearPrefix], index, fun _ _ => rfl, live⟩
  | succ n ih =>
    let before := clearPrefix s n
    have earlier := ih (by omega)
    have atLoop : before.rip = s.rip := by
      rw [show before.rip = _ from earlier.cursor, if_neg (by omega : n ≠ 14), BitVec.add_zero]
    have step := clearWord_effect before ⟨n, by omega⟩ earlier.live earlier.index (by rw [atLoop]; exact canonicalPC)
    change ClearPrefixView s (run clearWord before) (n + 1)
    refine ⟨?_, ?_, step.index, fun r other => (step.regs r other).trans (earlier.regs r other), step.live⟩
    · rw [step.memory, show before.mem = _ from earlier.memory, earlier.regs .r12 (by decide)]
      rfl
    · rw [step.cursor, atLoop]

end Crypto.SHA512OneShot.X86_64
