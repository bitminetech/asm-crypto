import Proofs.BlsG2Double.X86Code
import Proofs.BlsFpMul.X86Call
import Proofs.Poly1305.X86AeadEffects

set_option autoImplicit false

namespace Crypto.BlsG2Double.X86_64

variable [FeatureProfile]

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpNeg (Words)
open Crypto.Poly1305.X86_64 (loadWord saveWord execute_append load_word_effect save_word_effect)
private theorem lea_from (s : Cpu) (dst src : GPR) (offset : Val) (len : Nat) (live : s.ms = none) :
    step ⟨.lea .q dst (fromReg src offset), len⟩ s =
      {s with regs := s.regs.set dst (s.regs.get src + offset), rip := s.rip + BitVec.ofNat 64 len} := by
  simp [step, live, Cpu.stopped, fromReg, Ea.addr, Ea.offset, Cpu.setReg, Cpu.setRip,
    Value.writeView_q, BitVec.add_comm]

def scanInit : List Instr :=
  [⟨.lea .q .rcx (fromReg .rbp 192), 7⟩, ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩]

def scanCode : List Instr := scanInit ++ (List.replicate 12 testWord).flatten
def compare : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
theorem zero_split : zeroTest = scanCode ++ [compare] := rfl

def scanned (s : Cpu) := execute scanCode s

def reduceOne (s : Cpu) : Val := s.regs.get .rax ||| s.mem.readSize .q (s.regs.get .rcx)

theorem fold_effect (s : Cpu) (live : s.ms = none) :
    execute testWord s = {s with
      regs := (s.regs.set .rax (reduceOne s)).set .rcx (s.regs.get .rcx + 8#64)
      flags := Flags.logic .q (reduceOne s) (s.oracle.bits s.oracle.cursor) s.flags
      oracle := { s.oracle with cursor := s.oracle.cursor + 1 }
      rip := s.rip + 7#64 } := by
  have orStep := step_or_reg_op (s := s) (len := 3) .q .rax false
    (.mem (fromReg .rcx)) (show Live s from live) rfl
  change step ⟨.lea .q .rcx (fromReg .rcx 8), 4⟩
    (step ⟨.bin .or .q (.reg .rax) (.mem (fromReg .rcx)), 3⟩ s) = _
  rw [orStep, lea_from _ _ _ _ _ (by exact live)]
  simp (config := {decide := true}) [reduceOne, Regs.get_set_ne, Cpu.readMem, Cpu.readOperand,
    Cpu.getReg, Value.trunc_q, Value.writeView_q, Ea.addr, Ea.offset, fromReg, BitVec.add_assoc]

structure ScanFacts (s : Cpu) : Prop where
  reduced : (scanned s).regs.get .rax = ((readLimbs s.mem (s.regs.get .rbp + 192#64)).orReduce |||
    (readLimbs s.mem (s.regs.get .rbp + 240#64)).orReduce)
  memory : (scanned s).mem = s.mem
  kept (r : GPR) (na : r ≠ .rax) (nc : r ≠ .rcx) : (scanned s).regs.get r = s.regs.get r
  live : (scanned s).ms = none
  pc : (scanned s).rip = s.rip + 93#64

theorem start_effect (s : Cpu) (live : s.ms = none) :
    execute scanInit s = {s with
      regs := (s.regs.set .rcx (s.regs.get .rbp + 192#64)).set .rax 0
      flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor + 1}
      rip := s.rip + 9#64} := by
  change step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
    (step ⟨.lea .q .rcx (fromReg .rbp 192), 7⟩ s) = _
  rw [lea_from _ _ _ _ _ live, step_xor_reg_reg .d .rax .rax (by exact live)]
  simp [Value.writeView, Value.trunc, BitVec.add_assoc]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 7000000 in
theorem scan_effect (s : Cpu) (live : s.ms = none) : ScanFacts s := by
  have unfoldScans : (List.replicate 12 testWord).flatten =
      testWord ++ (testWord ++ (testWord ++ (testWord ++ (testWord ++ (testWord ++ (testWord ++ (testWord ++ (testWord ++ (testWord ++ (testWord ++ (testWord))))))))))) := rfl
  constructor
  · simp (config := {decide := true}) [scanned, scanCode, unfoldScans, execute_append, start_effect _ live,
      fold_effect, reduceOne, Regs.get_set_same, Regs.get_set_ne, readLimbs, Words.orReduce,
      BitVec.add_assoc, BitVec.or_assoc, live]
  · simp [scanned, scanCode, unfoldScans, execute_append, start_effect _ live, fold_effect, live]
  · intro r na nc
    simp [scanned, scanCode, unfoldScans, execute_append, start_effect _ live, fold_effect, live,
      Regs.get_set_ne, Ne.symm na, Ne.symm nc]
  · simp [scanned, scanCode, unfoldScans, execute_append, start_effect _ live, fold_effect, live]
  · simp [scanned, scanCode, unfoldScans, execute_append, start_effect _ live, fold_effect, live, BitVec.add_assoc]

theorem cmove_effect (s : Cpu) (live : s.ms = none) :
    step ⟨.cmov .e .q .rax (.reg .r9), 4⟩ s = {s with
      regs := s.regs.set .rax (if s.flags.zf then s.regs.get .r9 else s.regs.get .rax)
      rip := s.rip + 4#64} := by
  simp [step, Cpu.stopped, live, Cc.eval, Cpu.readOperand, Cpu.getReg, Cpu.setReg,
    Cpu.setRip, Value.writeView_q, Value.trunc_q]

theorem zero_flag (s : Cpu) (live : s.ms = none) :
    (execute zeroTest s).flags.zf = (((readLimbs s.mem (s.regs.get .rbp+192#64)).orReduce |||
      (readLimbs s.mem (s.regs.get .rbp+240#64)).orReduce) == 0#64) := by
  have scan := scan_effect s live
  rw [zero_split, execute_append]
  change (step compare (scanned s)).flags.zf = _
  unfold compare
  rw [step_test_reg_reg (s := scanned s) (len := 3) .q .rax .rax (show Live (scanned s) from scan.live)]
  simp [Flags.logic, Flags.fromResult, Cpu.getReg, Value.isZero, scan.reduced]

structure Selection (i : Nat) (s t : Cpu) : Prop where
  memory : t.mem = s.mem.writeSize .q (s.regs.get .rbx+BitVec.ofNat 64 (8*i))
    (if s.flags.zf then s.mem.readSize .q (s.regs.get .rbp+BitVec.ofNat 64 (8*i))
      else s.mem.readSize .q (s.regs.get .rsp+BitVec.ofNat 64 (96+8*i)))
  live : t.ms = none
  flag : t.flags.zf = s.flags.zf
  kept (r : GPR) (notAcc : r ≠ .rax) (notInput : r ≠ .r9) : t.regs.get r = s.regs.get r
  pc : t.rip = s.rip + BitVec.ofNat 64 (((selectWord i).map Instr.len).sum)

theorem select_effect (i : Nat) (s : Cpu) (live : s.ms = none) :
    Selection i s (execute (selectWord i) s) := by
  let off := 8*i
  let oldWidth := if off < 128 then 4 else 7
  let outWidth := if off = 0 then 3 else if off < 128 then 4 else 7
  let loadNew := loadWord .rax .rsp (BitVec.ofNat 64 (96+off)) (if 96 + off < 128 then 5 else 8)
  let loadOld := loadWord .r9 .rbp (BitVec.ofNat 64 off) oldWidth
  let cmove : Instr := ⟨.cmov .e .q .rax (.reg .r9), 4⟩
  let store := saveWord .rbx (BitVec.ofNat 64 off) .rax outWidth
  let a := step loadNew s
  let b := step loadOld a
  let c := step cmove b
  have new := load_word_effect s .rax .rsp (BitVec.ofNat 64 (96+off)) (if 96 + off < 128 then 5 else 8) live
  have old := load_word_effect a .r9 .rbp (BitVec.ofNat 64 off) oldWidth ((congrArg Cpu.ms new).trans live)
  have select := cmove_effect b ((congrArg Cpu.ms old).trans ((congrArg Cpu.ms new).trans live))
  have save := save_word_effect c .rbx (BitVec.ofNat 64 off) .rax outWidth
    ((congrArg Cpu.ms select).trans ((congrArg Cpu.ms old).trans ((congrArg Cpu.ms new).trans live)))
  change Selection i s (step store c)
  change step store c = _ at save
  rw [save]
  have next (r : GPR) (na : r ≠ .rax) (nb : r ≠ .r9) : c.regs.get r = s.regs.get r := by
    change (step cmove b).regs.get r = _
    rw [select, Regs.get_set_ne _ _ _ _ (Ne.symm na)]
    change (step loadOld a).regs.get r = _
    rw [old, Regs.get_set_ne _ _ _ _ (Ne.symm nb)]
    change (step loadNew s).regs.get r = _
    rw [new, Regs.get_set_ne _ _ _ _ (Ne.symm na)]
  constructor
  · have oldBase : a.regs.get .rbp = s.regs.get .rbp := by
      change (step loadNew s).regs.get .rbp = _
      rw [new]
      simp [Regs.get_set_ne]
    change c.mem.writeSize .q (c.regs.get .rbx + _) (c.regs.get .rax) = _
    rw [next .rbx (by decide) (by decide)]
    change (step cmove b).mem.writeSize .q _ ((step cmove b).regs.get .rax) = _
    rw [select, Regs.get_set_same]
    change (step loadOld a).mem.writeSize .q _
      (if (step loadOld a).flags.zf then (step loadOld a).regs.get .r9 else (step loadOld a).regs.get .rax) = _
    rw [old, Regs.get_set_same]
    simp only [show .r9 ≠ (GPR.rax) by decide, Regs.get_set_ne, oldBase]
    change (step loadNew s).mem.writeSize .q _
      (if (step loadNew s).flags.zf then (step loadNew s).mem.readSize .q _
        else (step loadNew s).regs.get .rax) = _
    rw [new, Regs.get_set_same]
  · exact (congrArg Cpu.ms select).trans ((congrArg Cpu.ms old).trans ((congrArg Cpu.ms new).trans live))
  · change c.flags.zf = s.flags.zf
    dsimp only [c]
    rw [select]
    change b.flags.zf = s.flags.zf
    dsimp only [b]
    rw [old]
    change a.flags.zf = s.flags.zf
    dsimp only [a]
    rw [new]
  · exact next
  · simp [selectWord, loadWord, saveWord, c, b, a, cmove, loadOld, loadNew, new, old, select,
      Nat.add_assoc, BitVec.ofNat_add, BitVec.add_assoc, off, oldWidth, outWidth]

end Crypto.BlsG2Double.X86_64
