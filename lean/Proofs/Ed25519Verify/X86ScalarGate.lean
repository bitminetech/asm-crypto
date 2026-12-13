import Proofs.Ed25519Verify.X86Code
import Proofs.ModularAdd.X86Subtract
import Proofs.X25519Add.X86Arithmetic
import Proofs.X25519Add.FieldLayout
import Reference.Ed25519ScalarAdd
import Proofs.KzgFrFromBytes.Compare

namespace Crypto.Ed25519.Verify.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect)
open Crypto.P256.ModAdd (Words subWord subLimbs)
open Crypto.P256.ModAdd.X86_64 (step_sub_operand step_sbb_operand sub_borrow sbb_borrow)
open Crypto.Kzg.FrFromBytes (borrow_limbs)

def loadOrder : Instr :=
  ⟨.lea .q .rcx {ripRel := true, disp := 0x1a21}, 7⟩

def compareWord (carried : Bool) (offset : Val) : List Instr :=
  [loadWord .rax .r12 (32#64 + offset) 5,
    ⟨.bin (if carried then .sbb else .sub) .q (.reg .rax) (.mem (fromReg .rcx offset)),
      if carried then 4 else 3⟩]

def compareWords : List Instr :=
  compareWord false 0 ++ compareWord true 8 ++ compareWord true 16 ++ compareWord true 24

def orderBranch : Instr := ⟨.jcc .ae 0x190, 6⟩

set_option maxRecDepth 12000 in
theorem gate_decodes :
    ((image.drop 18).take 10).mapM decode = some ([loadOrder] ++ compareWords ++ [orderBranch]) := by
  decide +kernel

def readWords (m : Mem) (base : Val) : Words :=
  ⟨m.readSize .q base, m.readSize .q (base + 8#64),
    m.readSize .q (base + 16#64), m.readSize .q (base + 24#64)⟩

def signatureScalar (s : Cpu) : Words := readWords s.mem (s.regs.get .r12 + 32#64)

def scalarOrder (s : Cpu) : Words := readWords s.mem (s.regs.get .rcx)

structure WordComparison (carried : Bool) (offset : Val) (s t : Cpu) : Prop where
  borrow : t.flags.cf = (subWord
    (s.mem.readSize .q (s.regs.get .r12 + 32#64 + offset))
    (s.mem.readSize .q (s.regs.get .rcx + offset)) (carried && s.flags.cf)).2
  memory : t.mem = s.mem
  saved : ∀ r, r ≠ .rax → t.regs.get r = s.regs.get r
  live : t.ms = none
  pc : t.rip = s.rip + (if carried then 9 else 8)

theorem word_compare (carried : Bool) (offset : Val) (s : Cpu) (live : s.ms = none) :
    WordComparison carried offset s (execute (compareWord carried offset) s) := by
  cases carried <;> simp only [compareWord, Bool.false_eq_true, if_false, if_true,
    execute, List.foldl_cons, List.foldl_nil, load_word_effect _ _ _ _ _ live]
  · rw [step_sub_operand _ _ _ _ (by exact live) rfl]
    constructor <;> simp [Cpu.readOperand, Cpu.readMem, Cpu.setFlags, Cpu.setReg, Cpu.setRip,
      Ea.addr, Ea.offset, fromReg, Regs.get_set_same, Regs.get_set_ne, sub_borrow,
      live, BitVec.add_assoc]
    intro r away
    simp [Regs.get_set_ne, Ne.symm away]
  · rw [step_sbb_operand _ _ _ _ (by exact live) rfl]
    constructor <;> simp [Cpu.readOperand, Cpu.readMem, Cpu.setFlags, Cpu.setReg, Cpu.setRip,
      Ea.addr, Ea.offset, fromReg, Regs.get_set_same, Regs.get_set_ne, sbb_borrow,
      live, BitVec.add_assoc]
    intro r away
    simp [Regs.get_set_ne, Ne.symm away]

structure Comparison (s t : Cpu) : Prop where
  borrow : t.flags.cf = (subLimbs (signatureScalar s) (scalarOrder s)).2
  memory : t.mem = s.mem
  saved : ∀ r, r ≠ .rax → t.regs.get r = s.regs.get r
  pc : t.rip = s.rip + 35#64
  live : t.ms = none

private def borrowAfter (s : Cpu) (offset : Val) (incoming : Bool) : Bool :=
  (subWord (s.mem.readSize .q (s.regs.get .r12 + 32#64 + offset))
    (s.mem.readSize .q (s.regs.get .rcx + offset)) incoming).2

private theorem borrow_rebase {carried offset s t} (prior : WordComparison carried offset s t)
    (next : Val) (incoming : Bool) :
    borrowAfter t next incoming = borrowAfter s next incoming := by
  rw [borrowAfter, borrowAfter, prior.saved .r12 (by decide), prior.saved .rcx (by decide), prior.memory]

private theorem next_borrow (off : Val) (s : Cpu) (live : s.ms = none) :
    (execute (compareWord true off) s).flags.cf = borrowAfter s off s.flags.cf := by
  simpa only [Bool.true_and] using (word_compare true off s live).borrow

theorem compare_effect (s : Cpu) (live : s.ms = none) :
    Comparison s (execute compareWords s) := by
  simp only [compareWords, Crypto.Poly1305.X86_64.execute_append]
  let a := execute (compareWord false 0) s
  let b := execute (compareWord true 8) a
  let c := execute (compareWord true 16) b
  let t := execute (compareWord true 24) c
  change Comparison s t
  have first := word_compare false 0 s live
  have second := word_compare true 8 a first.live
  have third := word_compare true 16 b second.live
  have fourth := word_compare true 24 c third.live
  have aBorrow : a.flags.cf = borrowAfter s 0 false := first.borrow
  have bBorrow : b.flags.cf = borrowAfter s 8 (borrowAfter s 0 false) := by
    rw [show b.flags.cf = borrowAfter a 8 a.flags.cf from next_borrow _ _ first.live,
      borrow_rebase first, aBorrow]
  have cBorrow : c.flags.cf = borrowAfter s 16 (borrowAfter s 8 (borrowAfter s 0 false)) := by
    rw [show c.flags.cf = borrowAfter b 16 b.flags.cf from next_borrow _ _ second.live,
      borrow_rebase second, borrow_rebase first, bBorrow]
  refine ⟨?_, fourth.memory.trans (third.memory.trans (second.memory.trans first.memory)), ?_, ?_, fourth.live⟩
  · rw [show t.flags.cf = borrowAfter c 24 c.flags.cf from next_borrow _ _ third.live,
      borrow_rebase third, borrow_rebase second, borrow_rebase first, cBorrow]
    simp only [borrowAfter, signatureScalar, scalarOrder, readWords, subLimbs,
      show (0 : Val) = 0#64 from rfl, BitVec.add_zero]
    rfl
  · intro r h
    exact (fourth.saved r h).trans ((third.saved r h).trans ((second.saved r h).trans (first.saved r h)))
  · rw [show t.rip = c.rip + 9#64 from fourth.pc, show c.rip = b.rip + 9#64 from third.pc,
      show b.rip = a.rip + 9#64 from second.pc, show a.rip = s.rip + 8#64 from first.pc]
    simp only [BitVec.add_assoc]
    rfl

theorem compare_accept (s : Cpu) (live : s.ms = none) :
    (execute compareWords s).flags.cf = true ↔ (signatureScalar s).value < (scalarOrder s).value := by
  rw [(compare_effect s live).borrow, borrow_limbs]

def fieldAt (s : Cpu) (p : Val) : Vector UInt8 32 :=
  (Crypto.X25519.Add.X86_64.memoryWords s p).bytes
open EthLib.Base.ByteOrder (ofLE)

theorem readWords_value (s : Cpu) (p : Val) :
    (readWords s.mem p).value = ofLE (fieldAt s p) := by
  rw [fieldAt, Crypto.X25519.Add.ofLE_words]
  rfl

def scalarGate (s : Cpu) : Cpu := execute ([loadOrder] ++ compareWords ++ [orderBranch]) s

theorem order_lea (s : Cpu) (live : s.ms = none) :
    step loadOrder s =
      {s with regs := s.regs.set .rcx (s.rip + 0x1a28#64), rip := s.rip + 7#64} := by
  simp [loadOrder, step, Cpu.stopped, live, Op.lockIllegal, Ea.offset, Cpu.setReg, Cpu.setRip,
    Value.writeView_q, BitVec.add_assoc]

attribute [local irreducible] fieldAt readWords in
set_option maxHeartbeats 2500000 in
/-- The physically linked JAE skips verification exactly for a noncanonical S. -/
theorem scalar_gate (s : Cpu) (live : s.ms = none)
    (order : ofLE (fieldAt s (s.rip + 0x1a28#64)) = ScalarAdd.order)
    (target : canonical (s.rip + 0x1c0#64) = true) :
    let t := scalarGate s
    t.rip = s.rip + (if ofLE (fieldAt s (s.regs.get .r12 + 32#64)) < ScalarAdd.order
      then 48#64 else 0x1c0#64) ∧
    t.mem = s.mem ∧ t.ms = none ∧ ∀ r, r ≠ .rax → r ≠ .rcx → t.regs.get r = s.regs.get r := by
  let ready := step loadOrder s
  have hr : ready = {s with
      regs := s.regs.set .rcx (s.rip + 0x1a28#64)
      rip := s.rip + 7#64} := order_lea s live
  have running : ready.ms = none := by rw [hr]; exact live
  let compared := execute compareWords ready
  have c := compare_effect ready running
  have site : compared.rip = s.rip + 42#64 := by
    rw [show compared.rip = _ from c.pc, hr, BitVec.add_assoc]
    rfl
  have memory : ready.mem = s.mem := by rw [hr]
  have arg : ready.regs.get .r12 = s.regs.get .r12 := by
    rw [hr]
    exact Regs.get_set_ne s.regs .rcx .r12 _ (by decide)
  have orderAddress : ready.regs.get .rcx = s.rip + 0x1a28#64 := by
    rw [hr]
    exact Regs.get_set_same s.regs .rcx (s.rip + 0x1a28#64)
  have scalar : (signatureScalar ready).value = ofLE (fieldAt s (s.regs.get .r12 + 32#64)) := by
    change (readWords ready.mem (ready.regs.get .r12 + 32#64)).value = _
    simp only [arg, memory]
    exact readWords_value s _
  have lower : (scalarOrder ready).value = ScalarAdd.order := by
    change (readWords ready.mem (ready.regs.get .rcx)).value = _
    simp only [orderAddress, memory]
    rw [readWords_value]
    exact order
  have admitted : compared.flags.cf = true ↔
      ofLE (fieldAt s (s.regs.get .r12 + 32#64)) < ScalarAdd.order :=
    (compare_accept ready running).trans (by rw [scalar, lower])
  unfold scalarGate
  rw [Crypto.Poly1305.X86_64.execute_append, Crypto.Poly1305.X86_64.execute_append]
  change (step orderBranch compared).rip = _ ∧ (step orderBranch compared).mem = _ ∧
    (step orderBranch compared).ms = _ ∧
    ∀ r, r ≠ .rax → r ≠ .rcx → (step orderBranch compared).regs.get r = s.regs.get r
  rw [orderBranch, step_jcc _ _ (show Live compared from c.live) (fun _ => by
    rw [site, BitVec.add_assoc, BitVec.add_assoc]
    exact target)]
  refine ⟨?_, c.memory.trans (by rw [hr]), c.live, ?_⟩
  · change (if Cc.ae.eval compared.flags then compared.rip + 6#64 + 0x190#64 else
      compared.rip + 6#64) = _
    change (if !compared.flags.cf then _ else _) = _
    rw [site]
    by_cases h : ofLE (fieldAt s (s.regs.get .r12 + 32#64)) < ScalarAdd.order
    · rw [if_pos h, admitted.mpr h]
      simp only [Bool.not_true, Bool.false_eq_true, if_false, BitVec.add_assoc]
      rfl
    · have rejected : compared.flags.cf = false := Bool.eq_false_iff.mpr (mt admitted.mp h)
      rw [if_neg h, rejected]
      simp only [Bool.not_false, if_true, BitVec.add_assoc]
      rfl
  · intro r acc order
    change compared.regs.get r = _
    rw [c.saved r acc, hr]
    exact Regs.get_set_ne _ _ _ _ (Ne.symm order)

end Crypto.Ed25519.Verify.X86_64
