import Proofs.P256PointLoad.X86Coordinates
import Proofs.KzgFrFromBytes.Compare

namespace Crypto.P256.PointLoad.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.P256.ModAdd (Words subWord subLimbs)
open Crypto.P256.ModAdd.X86_64 (step_sub_operand step_sbb_operand sub_borrow sbb_borrow)
open Crypto.Kzg.FrFromBytes (borrow_limbs)

set_option maxRecDepth 16000
set_option maxHeartbeats 9000000

def compareWord (carried : Bool) (reg : GPR) (off : Val) : List Instr :=
  [⟨.mov .q (.reg .rax) (.reg reg), 3⟩,
    ⟨.bin (if carried then .sbb else .sub) .q (.reg .rax) (.mem (fromReg .r15 off)),
      if carried then 4 else 3⟩]

def compareModulus : List Instr :=
  compareWord false .r8 0 ++ compareWord true .r9 8 ++ compareWord true .r10 16 ++ compareWord true .r11 24

private def decodedSlice (i count : Nat) :=
  ((PointLoadImage.X86_64.instructions.drop i).take count).mapM decodeChunk

theorem comparison_images : decodedSlice 21 8 = some compareModulus ∧
    decodedSlice 43 8 = some compareModulus := by decide +kernel

def modulusWordsAt (s : Cpu) : Words :=
  let base := s.regs.get .r15
  ⟨s.mem.readSize .q base, s.mem.readSize .q (base + 8#64), s.mem.readSize .q (base + 16#64),
    s.mem.readSize .q (base + 24#64)⟩

def copyInput (s : Cpu) (reg : GPR) : Cpu :=
  {s with regs := s.regs.set .rax (s.regs.get reg), rip := s.rip + 3#64}

theorem copy_input (s : Cpu) (reg : GPR) (live : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.reg reg), 3⟩ s = copyInput s reg := by
  simp [copyInput, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg, Value.writeView]

private structure WordComparison (carried : Bool) (reg : GPR) (off : Val) (s t : Cpu) : Prop where
  borrow : t.flags.cf = (subWord (s.regs.get reg) (s.mem.readSize .q (s.regs.get .r15 + off))
    (carried && s.flags.cf)).2
  memory : t.mem = s.mem
  saved : ∀ r, r ≠ .rax → t.regs.get r = s.regs.get r
  live : t.ms = none
  pc : t.rip = s.rip + (if carried then 7 else 6)

private theorem word_compare (carried : Bool) (reg : GPR) (off : Val) (s : Cpu) (live : s.ms = none) :
    WordComparison carried reg off s (execute (compareWord carried reg off) s) := by
  have copyLive : (copyInput s reg).ms = none := live
  cases carried <;> simp only [compareWord, Bool.false_eq_true, Bool.true_eq, if_false, if_true,
    execute, List.foldl_cons, List.foldl_nil, copy_input _ _ live]
  · rw [step_sub_operand _ _ _ _ copyLive rfl]
    constructor <;> simp [copyInput, Cpu.readOperand, Cpu.readMem, Cpu.setFlags, Cpu.setReg, Cpu.setRip,
      Cpu.getReg, Ea.addr, Ea.offset, fromReg, Regs.get_set_same, Regs.get_set_ne, sub_borrow,
      live, BitVec.add_assoc]
    intro r away
    simp [Regs.get_set_ne, Ne.symm away]
  · rw [step_sbb_operand _ _ _ _ copyLive rfl]
    constructor <;> simp [copyInput, Cpu.readOperand, Cpu.readMem, Cpu.setFlags, Cpu.setReg, Cpu.setRip,
      Cpu.getReg, Ea.addr, Ea.offset, fromReg, Regs.get_set_same, Regs.get_set_ne, sbb_borrow,
      live, BitVec.add_assoc]
    intro r away
    simp [Regs.get_set_ne, Ne.symm away]

structure Comparison (s t : Cpu) : Prop where
  borrow : t.flags.cf = (subLimbs (limbs s) (modulusWordsAt s)).2
  memory : t.mem = s.mem
  saved : ∀ r, r ≠ .rax → t.regs.get r = s.regs.get r
  pc : t.rip = s.rip + 27#64
  live : t.ms = none

private def borrowAfter (s : Cpu) (reg : GPR) (off : Val) (incoming : Bool) : Bool :=
  (subWord (s.regs.get reg) (s.mem.readSize .q (s.regs.get .r15 + off)) incoming).2

private theorem borrow_rebase {carried reg off s t} (prior : WordComparison carried reg off s t)
    (next : GPR) (offset : Val) (incoming : Bool) (preserved : next ≠ .rax) :
    borrowAfter t next offset incoming = borrowAfter s next offset incoming := by
  rw [borrowAfter, borrowAfter, prior.saved _ preserved, prior.saved .r15 (by decide), prior.memory]

private theorem compare_borrow (reg : GPR) (off : Val) (s : Cpu) (live : s.ms = none) :
    (execute (compareWord true reg off) s).flags.cf = borrowAfter s reg off s.flags.cf := by
  simpa only [Bool.true_and] using (word_compare true reg off s live).borrow

theorem compare_effect (s : Cpu) (live : s.ms = none) : Comparison s (execute compareModulus s) := by
  simp only [compareModulus, execute_append]
  let a := execute (compareWord false .r8 0) s
  let b := execute (compareWord true .r9 8) a
  let c := execute (compareWord true .r10 16) b
  let t := execute (compareWord true .r11 24) c
  change Comparison s t
  have first := word_compare false .r8 0 s live
  have second := word_compare true .r9 8 a first.live
  have third := word_compare true .r10 16 b second.live
  have fourth := word_compare true .r11 24 c third.live
  have aBorrow : a.flags.cf = borrowAfter s .r8 0 false := first.borrow
  have bBorrow : b.flags.cf = borrowAfter s .r9 8 (borrowAfter s .r8 0 false) := by
    rw [show b.flags.cf = borrowAfter a .r9 8 a.flags.cf from compare_borrow .r9 8 a first.live,
      borrow_rebase first .r9 8 _ (by decide), aBorrow]
  have cBorrow : c.flags.cf = borrowAfter s .r10 16 (borrowAfter s .r9 8 (borrowAfter s .r8 0 false)) := by
    rw [show c.flags.cf = borrowAfter b .r10 16 b.flags.cf from compare_borrow .r10 16 b second.live,
      borrow_rebase second .r10 16 _ (by decide), borrow_rebase first .r10 16 _ (by decide), bBorrow]
  refine ⟨?_, fourth.memory.trans (third.memory.trans (second.memory.trans first.memory)), ?_, ?_, fourth.live⟩
  · rw [show t.flags.cf = borrowAfter c .r11 24 c.flags.cf from compare_borrow .r11 24 c third.live,
      borrow_rebase third .r11 24 _ (by decide), borrow_rebase second .r11 24 _ (by decide),
      borrow_rebase first .r11 24 _ (by decide), cBorrow]
    simp only [borrowAfter, limbs, modulusWordsAt, subLimbs, show (0 : Val) = 0#64 from rfl, BitVec.add_zero]
    rfl
  · intro r h
    exact (fourth.saved r h).trans ((third.saved r h).trans ((second.saved r h).trans (first.saved r h)))
  · rw [show t.rip = c.rip + 7#64 from fourth.pc, show c.rip = b.rip + 7#64 from third.pc,
      show b.rip = a.rip + 7#64 from second.pc, show a.rip = s.rip + 6#64 from first.pc]
    simp only [BitVec.add_assoc]
    rfl

theorem compare_accept (s : Cpu) (live : s.ms = none) :
    (execute compareModulus s).flags.cf = true ↔ (limbs s).value < (modulusWordsAt s).value := by
  rw [(compare_effect s live).borrow, borrow_limbs]

end Crypto.P256.PointLoad.X86_64
