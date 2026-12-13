import Proofs.Ed25519Verify.X86ScalarGate
import X86.Effects

namespace Crypto.Ed25519.Verify.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect)

def compareFirst : List Instr :=
  [loadWord .rax .rsp 0 4, ⟨.bin .xor .q (.reg .rax) (.mem (fromReg .r12 0)), 4⟩]

def compareNext (off : Val) : List Instr :=
  [loadWord .rcx .rsp off 5, ⟨.bin .xor .q (.reg .rcx) (.mem (fromReg .r12 off)), 5⟩,
    ⟨.bin .or .q (.reg .rax) (.reg .rcx), 3⟩]

def compareCode : List Instr := compareFirst ++ compareNext 8 ++ compareNext 16 ++ compareNext 24

def flagCode : List Instr := [⟨.setcc .e (.reg .rax), 3⟩, ⟨.movx .zero .d .b .rax (.reg .rax), 3⟩]

set_option maxRecDepth 12000 in
theorem comparison_decodes :
    ((image.drop 78).take 13).mapM decode = some (compareCode ++ flagCode) := by
  decide +kernel

def difference (s : Cpu) (off : Val) : Val :=
  s.mem.readSize .q (s.regs.get .rsp + off) ^^^ s.mem.readSize .q (s.regs.get .r12 + off)

structure Accumulator (s t : Cpu) (value : Val) (bytes : Val) : Prop where
  acc : t.regs.get .rax = value
  stack : t.regs.get .rsp = s.regs.get .rsp
  signature : t.regs.get .r12 = s.regs.get .r12
  valid : t.regs.get .r13 = s.regs.get .r13
  zf : t.flags.zf = (value == 0)
  memory : t.mem = s.mem
  live : t.ms = none
  pc : t.rip = s.rip + bytes

theorem first (s : Cpu) (live : s.ms = none) :
    Accumulator s (execute compareFirst s) (difference s 0) 8 := by
  simp only [compareFirst, execute, List.foldl_cons, List.foldl_nil, load_word_effect _ _ _ _ _ live]
  rw [step_xor_reg_op _ _ false _ (by exact live) rfl]
  constructor <;> simp [difference, Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset, fromReg,
    Cpu.getReg, Regs.get_set_same, Regs.get_set_ne,
    Flags.logic, Flags.fromResult, Value.isZero, live, BitVec.add_assoc]

theorem next (s : Cpu) (off : Val) (live : s.ms = none) :
    Accumulator s (execute (compareNext off) s) (s.regs.get .rax ||| difference s off) 13 := by
  simp only [compareNext, execute, List.foldl_cons, List.foldl_nil, load_word_effect _ _ _ _ _ live]
  rw [step_xor_reg_op _ _ false _ (by exact live) rfl]
  rw [step_or_reg_reg _ _ _ (by exact live)]
  constructor <;> simp [difference, Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset, fromReg,
    Cpu.getReg, Regs.get_set_same, Regs.get_set_ne,
    Flags.logic, Flags.fromResult, Value.isZero, live, BitVec.add_assoc]

private theorem rebase {s t v n} (a : Accumulator s t v n) (off : Val) :
    difference t off = difference s off := by
  rw [difference, difference, a.stack, a.signature, a.memory]

def totalDifference (s : Cpu) : Val :=
  difference s 0 ||| difference s 8 ||| difference s 16 ||| difference s 24

theorem compared (s : Cpu) (live : s.ms = none) :
    Accumulator s (execute compareCode s) (totalDifference s) 47 := by
  simp only [compareCode, Crypto.Poly1305.X86_64.execute_append]
  let a := execute compareFirst s
  let b := execute (compareNext 8) a
  let c := execute (compareNext 16) b
  let t := execute (compareNext 24) c
  change Accumulator s t _ _
  have aP := first s live
  have bP := next a 8 aP.live
  have cP := next b 16 bP.live
  have tP := next c 24 cP.live
  have eq : (c.regs.get .rax ||| difference c 24) = totalDifference s := by
    rw [cP.acc, bP.acc, aP.acc, rebase cP, rebase bP 24, rebase aP 24,
      rebase bP, rebase aP 16, rebase aP 8, totalDifference]
  refine ⟨tP.acc.trans eq, tP.stack.trans (cP.stack.trans (bP.stack.trans aP.stack)),
    tP.signature.trans (cP.signature.trans (bP.signature.trans aP.signature)),
    tP.valid.trans (cP.valid.trans (bP.valid.trans aP.valid)), tP.zf.trans (by rw [eq]),
    tP.memory.trans (cP.memory.trans (bP.memory.trans aP.memory)), tP.live, ?_⟩
  rw [show t.rip = _ from tP.pc, show c.rip = _ from cP.pc,
    show b.rip = _ from bP.pc, show a.rip = _ from aP.pc]
  simp only [BitVec.add_assoc]
  rfl

private theorem wordEquality (a b : Crypto.X25519.Add.Words) :
    (((a.low = b.low ∧ a.midLow = b.midLow) ∧ a.midHigh = b.midHigh) ∧ a.high = b.high) ↔
    a.bytes = b.bytes := by
  constructor
  · rintro ⟨⟨⟨a₀, a₁⟩, a₂⟩, a₃⟩
    have eq : a = b := by cases a; cases b; simp_all
    rw [eq]
  · intro same
    have vals := congrArg EthLib.Base.ByteOrder.ofLE same
    rw [Crypto.X25519.Add.ofLE_words, Crypto.X25519.Add.ofLE_words] at vals
    have eq : a = b := by
      cases a with
      | mk al am an ah =>
        cases b with
        | mk bl bm bn bh =>
          have a0 := al.isLt; have a1 := am.isLt; have a2 := an.isLt; have a3 := ah.isLt
          have b0 := bl.isLt; have b1 := bm.isLt; have b2 := bn.isLt; have b3 := bh.isLt
          simp only [Crypto.X25519.Add.Words.value, Crypto.X25519.Add.B] at vals
          congr 1 <;> apply BitVec.eq_of_toNat_eq <;> omega
    rw [eq]
    exact ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩


theorem difference_zero (s : Cpu) :
    totalDifference s = 0#64 ↔ fieldAt s (s.regs.get .rsp) = fieldAt s (s.regs.get .r12) := by
  simp only [totalDifference, difference, BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff,
    show (0 : Val) = 0#64 from rfl, BitVec.add_zero, fieldAt]
  exact wordEquality (Crypto.X25519.Add.X86_64.memoryWords s (s.regs.get .rsp))
    (Crypto.X25519.Add.X86_64.memoryWords s (s.regs.get .r12))

def storeFlag : Instr :=
  ⟨.mov .q (.mem (fromReg .r13 0)) (.reg .rax), 4⟩

def compareAndStore : List Instr := compareCode ++ flagCode ++ [storeFlag]

set_option maxRecDepth 12000 in
theorem flag_store_decodes :
    ((image.drop 78).take 14).mapM decode = some compareAndStore := by
  decide +kernel

theorem set_flag (s : Cpu) (live : s.ms = none) :
    let t := execute flagCode s
    t.regs.get .rax = (if s.flags.zf then 1#64 else 0#64) ∧
    t.regs.get .r13 = s.regs.get .r13 ∧ t.mem = s.mem ∧ t.ms = none ∧
    t.rip = s.rip + 6#64 := by
  simp only [flagCode, execute, List.foldl_cons, List.foldl_nil]
  rw [step_setcc_reg _ _ (show Live s from live)]
  rw [step_movx _ _ _ _ _ (by exact live)]
  simp only [Regs.get_set_same, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.r13),
    Cpu.getReg, Cc.eval, live, true_and, BitVec.add_assoc]
  have narrowed (previous : Val) (equal : Bool) :
      let byte := Value.writeView .b previous (if equal then 1 else 0)
      Value.writeView .d byte (Value.zext .b (Value.trunc .b byte)) =
        (if equal then 1#64 else 0#64) := by
    cases equal <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
      simp [Value.writeView, Value.zext, Value.trunc, Size.mask] <;> bv_kernel
  exact ⟨narrowed _ _, rfl⟩

theorem store_flag (s : Cpu) (live : s.ms = none) :
    step storeFlag s = {s with
      mem := s.mem.writeSize .q (s.regs.get .r13) (s.regs.get .rax)
      rip := s.rip + 4#64} := by
  rw [storeFlag, step_mov_mem_reg _ _ _ (show Live s from live) rfl]
  simp only [Ea.addr, Ea.offset, fromReg, Cpu.getReg, Value.trunc_q,
    show (0 : Val) = 0#64 from rfl, BitVec.add_zero]
  rfl

private theorem boolean_flag (x y : Vector UInt8 32) :
    (if decide (x = y) then 1#64 else 0#64) = (if x = y then 1#64 else 0#64) := by
  by_cases h : x = y <;> simp [h]

attribute [local irreducible] compareCode flagCode fieldAt in
set_option maxHeartbeats 1200000 in
theorem comparison_store (s : Cpu) (live : s.ms = none) :
    let t := execute compareAndStore s
    t.mem = s.mem.writeSize .q (s.regs.get .r13)
      (if fieldAt s (s.regs.get .rsp) = fieldAt s (s.regs.get .r12) then 1#64 else 0#64) ∧
    t.rip = s.rip + 57#64 ∧ t.ms = none := by
  simp only [compareAndStore, Crypto.Poly1305.X86_64.execute_append]
  let c := execute compareCode s
  let b := execute flagCode c
  have words := compared s live
  obtain ⟨v, dest, mem, running, pc⟩ := set_flag c words.live
  have f : c.flags.zf = decide (fieldAt s (s.regs.get .rsp) = fieldAt s (s.regs.get .r12)) := by
    rw [words.zf, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    exact difference_zero s
  have stored := store_flag b running
  have f' : b.regs.get .rax =
      (if fieldAt s (s.regs.get .rsp) = fieldAt s (s.regs.get .r12) then 1#64 else 0#64) :=
    v.trans ((congrArg (fun q : Bool => if q then 1#64 else 0#64) f).trans (boolean_flag _ _))
  change (step storeFlag b).mem = _ ∧ (step storeFlag b).rip = _ ∧ (step storeFlag b).ms = _
  rw [stored]
  refine ⟨?_, ?_, running⟩
  · change b.mem.writeSize .q (b.regs.get .r13) (b.regs.get .rax) = _
    simp only [show b.mem = _ from mem, show c.mem = _ from words.memory, show b.regs.get .r13 = _ from dest,
      show c.regs.get .r13 = _ from words.valid, f']
  · rw [show b.rip = _ from pc, words.pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl

end Crypto.Ed25519.Verify.X86_64
