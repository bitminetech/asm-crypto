import Proofs.Secp256k1Sign.Reduction
import Proofs.Secp256k1Sign.X86Input

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.P256.ModAdd (Words subLimbs)
open Crypto.P256.ModAdd.X86_64 (step_sub_operand step_sbb_operand sub_borrow sbb_borrow)
open Crypto.P256.PointLoad.X86_64 (limbs)
open Crypto.Secp256k1.PublicKey (order orderWords)
open Crypto.Kzg.FrFromDigest (digestAt digestValue digest_words_value)
open Crypto.X86_64 (byteView)
open ECDH.X86_64 (parentTrace trace_append observes)

set_option maxRecDepth 26000
set_option maxHeartbeats 5200000

def subtractOrder : List Instr :=
  [⟨.mov .q (.reg .rax) (.reg .r8), 3⟩,
   ⟨.bin .sub .q (.reg .rax) (.mem (fromReg .r15 0)), 3⟩,
   ⟨.mov .q (.reg .rdx) (.reg .r9), 3⟩,
   ⟨.bin .sbb .q (.reg .rdx) (.mem (fromReg .r15 8)), 4⟩,
   ⟨.mov .q (.reg .rcx) (.reg .r10), 3⟩,
   ⟨.bin .sbb .q (.reg .rcx) (.mem (fromReg .r15 16)), 4⟩,
   ⟨.mov .q (.reg .rsi) (.reg .r11), 3⟩,
   ⟨.bin .sbb .q (.reg .rsi) (.mem (fromReg .r15 24)), 4⟩]

def chooseReduced : List Instr :=
  [⟨.cmov .ae .q .r8 (.reg .rax), 4⟩,
   ⟨.cmov .ae .q .r9 (.reg .rdx), 4⟩,
   ⟨.cmov .ae .q .r10 (.reg .rcx), 4⟩,
   ⟨.cmov .ae .q .r11 (.reg .rsi), 4⟩]

def reduction := subtractOrder ++ chooseReduced

theorem reduction_bytes (os) : span os 46 12 = reduction ∧ span os 271 12 = reduction := by
  cases os <;> decide +kernel

def delta (s : Cpu) : Words :=
  ⟨s.regs.get .rax, s.regs.get .rdx, s.regs.get .rcx, s.regs.get .rsi⟩

structure Difference (s t : Cpu) : Prop where
  words : delta t = (subLimbs (limbs s) (modulusWordsAt s)).1
  flag : t.flags.cf = (subLimbs (limbs s) (modulusWordsAt s)).2
  old : limbs t = limbs s
  pc : t.rip = s.rip + 27#64
  memory : t.mem = s.mem
  regs : ∀ r, r ≠ .rax → r ≠ .rdx → r ≠ .rcx → r ≠ .rsi → t.regs.get r = s.regs.get r
  live : t.ms = none

private theorem move (s : Cpu) (dst src : GPR) (h : s.ms = none) :
    X86.step ⟨.mov .q (.reg dst) (.reg src), 3⟩ s =
      (s.setReg .q dst (s.regs.get src)).setRip (s.rip + 3#64) := by
  simp [X86.step, Cpu.stopped, h, Op.lockIllegal, Operand.locked, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg]

theorem subtract_effect (s : Cpu) (live : s.ms = none) : Difference s (execute subtractOrder s) := by
  simp only [subtractOrder, execute, List.foldl_cons, List.foldl_nil]
  rw [move _ _ _ live, step_sub_operand,
    move _ .rdx, step_sbb_operand _ .rdx,
    move _ .rcx, step_sbb_operand _ .rcx,
    move _ .rsi, step_sbb_operand _ .rsi]
  all_goals try rfl
  all_goals try exact live
  simp (config := {decide := true}) [Cpu.readOperand, Cpu.readMem, Cpu.setFlags, Cpu.setReg, Cpu.setRip,
    Ea.addr, Ea.offset, fromReg, Regs.get_set_same, Regs.get_set_ne, sub_borrow, sbb_borrow,
    live, BitVec.add_assoc]
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, rfl⟩
  all_goals try simp (config := {decide := true}) [limbs, delta, subLimbs, modulusWordsAt,
    Regs.get_set_ne, Regs.get_set_same, sbb_borrow]
  intro r a b c d
  simp [Regs.get_set_ne,Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d]

structure Chosen (s t : Cpu) : Prop where
  words : limbs t = if s.flags.cf then limbs s else delta s
  pc : t.rip = s.rip + 16#64
  memory : t.mem = s.mem
  regs : ∀ r, r ≠ .r8 → r ≠ .r9 → r ≠ .r10 → r ≠ .r11 → t.regs.get r = s.regs.get r
  live : t.ms = none

theorem choose_effect (s : Cpu) (live : s.ms = none) : Chosen s (execute chooseReduced s) := by
  simp only [chooseReduced, execute, List.foldl_cons, List.foldl_nil]
  simp (config := {decide := true}) [X86.step, Cpu.stopped, live,
    Cpu.readOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Regs.get_set_ne,
    Cc.eval, Value.writeView, BitVec.add_assoc]
  refine ⟨?_, rfl, rfl, ?_, rfl⟩
  · cases s.flags.cf <;> simp (config := {decide := true}) [limbs, delta, Regs.get_set_ne, Regs.get_set_same]
  · intro r a b c d
    simp [Regs.get_set_ne,Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d]

structure Reduced (s t : Cpu) : Prop where
  words : limbs t = reduceOrder (limbs s)
  pc : t.rip = s.rip + 43#64
  memory : t.mem = s.mem
  regs : ∀ r, r ≠ .rax → r ≠ .rdx → r ≠ .rcx → r ≠ .rsi →
    r ≠ .r8 → r ≠ .r9 → r ≠ .r10 → r ≠ .r11 → t.regs.get r = s.regs.get r
  live : t.ms = none

theorem reduction_effect (s : Cpu) (live : s.ms = none) (table : modulusWordsAt s = orderWords) :
    Reduced s (execute reduction s) := by
  have a := subtract_effect s live
  have b := choose_effect _ a.live
  rw [reduction, execute_append]
  refine ⟨?_, ?_, b.memory.trans a.memory, ?_, b.live⟩
  · rw [b.words,a.flag,a.old,a.words,table]; rfl
  · rw [b.pc,a.pc]; simp [BitVec.add_assoc]
  · intro r ax dx cx si i j k l
    exact (b.regs r i j k l).trans (a.regs r ax dx cx si)

theorem reduction_public {s t : Cpu} (pc : s.rip = t.rip)
    (base : s.regs.get .r15 = t.regs.get .r15) (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace reduction s = parentTrace reduction t := by
  simp (config := {decide := true}) [reduction, subtractOrder, chooseReduced, parentTrace, observes,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, X86.step, Cpu.stopped, liveS,
    liveT, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    BitVec.add_assoc, fromReg, pc, base, Ea.addr, Ea.offset, Regs.get_set_ne]

theorem decoded_hash (os) (s : Cpu) (live : s.ms = none) (table : modulusWordsAt s = orderWords) :
    (limbs (execute (span os 38 8 ++ span os 46 12) s)).value =
      digestValue (digestAt (byteView s.mem) (s.regs.get .rsi)) % order := by
  have h := read_input .hash s live
  rw [hash_bytes, (reduction_bytes os).1, execute_append,
    (reduction_effect _ h.live (h.table.trans table)).words, reduceOrder_value, h.words, digest_words_value]
  simp [Source.address, Source.base, Source.off]

end Crypto.Secp256k1.Sign.X86_64
