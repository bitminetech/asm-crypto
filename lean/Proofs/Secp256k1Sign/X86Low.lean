import Proofs.Secp256k1Sign.X86ExitTrace
import Proofs.Secp256k1Sign.X86Reduction

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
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

def negateScalar : List Instr :=
  [⟨.mov .q (.reg .rax) (.mem (fromReg .r15 0)), 3⟩,
   ⟨.bin .sub .q (.reg .rax) (.reg .r8), 3⟩,
   ⟨.mov .q (.reg .rdx) (.mem (fromReg .r15 8)), 4⟩,
   ⟨.bin .sbb .q (.reg .rdx) (.reg .r9), 3⟩,
   ⟨.mov .q (.reg .rcx) (.mem (fromReg .r15 16)), 4⟩,
   ⟨.bin .sbb .q (.reg .rcx) (.reg .r10), 3⟩,
   ⟨.mov .q (.reg .rsi) (.mem (fromReg .r15 24)), 4⟩,
   ⟨.bin .sbb .q (.reg .rsi) (.reg .r11), 3⟩]

def compareScalar : List Instr :=
  [⟨.bin .cmp .q (.reg .rax) (.reg .r8), 3⟩,
   ⟨.mov .q (.reg .rdi) (.reg .rdx), 3⟩,
   ⟨.bin .sbb .q (.reg .rdi) (.reg .r9), 3⟩,
   ⟨.mov .q (.reg .rdi) (.reg .rcx), 3⟩,
   ⟨.bin .sbb .q (.reg .rdi) (.reg .r10), 3⟩,
   ⟨.mov .q (.reg .rdi) (.reg .rsi), 3⟩,
   ⟨.bin .sbb .q (.reg .rdi) (.reg .r11), 3⟩]

def chooseLow : List Instr :=
  [⟨.cmov .b .q .r8 (.reg .rax), 4⟩,
   ⟨.cmov .b .q .r9 (.reg .rdx), 4⟩,
   ⟨.cmov .b .q .r10 (.reg .rcx), 4⟩,
   ⟨.cmov .b .q .r11 (.reg .rsi), 4⟩]


def normalize := (negateScalar ++ compareScalar) ++ chooseLow

theorem low_bytes (os) : span os 401 19 = normalize := by cases os <;> decide +kernel

structure Negated (s t : Cpu) : Prop where
  words : delta t = (subLimbs (modulusWordsAt s) (limbs s)).1
  flag : t.flags.cf = (subLimbs (modulusWordsAt s) (limbs s)).2
  old : limbs t = limbs s
  pc : t.rip = s.rip + 27#64
  memory : t.mem = s.mem
  regs : ∀ r, r ≠ .rax → r ≠ .rdx → r ≠ .rcx → r ≠ .rsi → t.regs.get r = s.regs.get r
  live : t.ms = none

private theorem lowLoad (s : Cpu) (dst : GPR) (off : Val) (len : Nat) (live : s.ms = none) :
    X86.step ⟨.mov .q (.reg dst) (.mem (fromReg .r15 off)),len⟩ s =
      (s.setReg .q dst (s.mem.readSize .q (s.regs.get .r15 + off))).setRip (s.rip + BitVec.ofNat 64 len) := by
  rw [step_mov_reg_mem .q dst _ live rfl]
  simp [Cpu.setReg, Cpu.setRip, Value.writeView_q, Ea.addr, Ea.offset, fromReg]

private theorem lowMove (s : Cpu) (dst src : GPR) (h : s.ms = none) :
    X86.step ⟨.mov .q (.reg dst) (.reg src), 3⟩ s =
      (s.setReg .q dst (s.regs.get src)).setRip (s.rip + 3#64) := by
  simp [X86.step, Cpu.stopped, h, Op.lockIllegal, Operand.locked, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg]

theorem negate_effect (s : Cpu) (live : s.ms = none) : Negated s (runOps negateScalar s) := by
  simp only [negateScalar, runOps, List.foldl_cons, List.foldl_nil]
  rw [lowLoad _ _ _ _ live, step_sub_operand,
    lowLoad _ .rdx, step_sbb_operand _ .rdx,
    lowLoad _ .rcx, step_sbb_operand _ .rcx,
    lowLoad _ .rsi, step_sbb_operand _ .rsi]
  all_goals try rfl
  all_goals try exact live
  simp (config := {decide := true}) [Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setReg, Cpu.setRip,
    Regs.get_set_same, Regs.get_set_ne, sub_borrow, sbb_borrow,
    live, BitVec.add_assoc]
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, rfl⟩
  all_goals try simp (config := {decide := true}) [limbs, delta, subLimbs, modulusWordsAt,
    Regs.get_set_ne, Regs.get_set_same, sbb_borrow]
  intro r a b c d
  simp [Regs.get_set_ne,Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d]

private theorem lowCmp (s : Cpu) (live : s.ms = none) :
    X86.step ⟨.bin .cmp .q (.reg .rax) (.reg .r8),3⟩ s =
      (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.regs.get .r8) s.flags)).setRip (s.rip + 3#64) := by
  simp [X86.step,Cpu.stopped,live,wellFormed2,Operand.isMem,Cpu.getReg,Cpu.readOperand]

structure ComparedLow (s t : Cpu) : Prop where
  flag : t.flags.cf = (subLimbs (delta s) (limbs s)).2
  old : limbs t = limbs s
  negated : delta t = delta s
  pc : t.rip = s.rip + 21#64
  memory : t.mem = s.mem
  regs : ∀ r, r ≠ .rdi → t.regs.get r = s.regs.get r
  live : t.ms = none

theorem compare_scalar (s : Cpu) (live : s.ms = none) : ComparedLow s (runOps compareScalar s) := by
  simp only [compareScalar,runOps,List.foldl_cons,List.foldl_nil]
  rw [lowCmp s live,lowMove _ _ .rdx,step_sbb_operand _ _ (.reg .r9),
    lowMove _ _ .rcx,step_sbb_operand _ _ (.reg .r10),lowMove _ _ .rsi,step_sbb_operand _ _ (.reg .r11)]
  all_goals try rfl
  all_goals try exact live
  simp (config := {decide := true}) [Cpu.readOperand,Cpu.setFlags,Cpu.setReg,Cpu.setRip,Cpu.getReg,
    Regs.get_set_same,Regs.get_set_ne,sub_borrow,sbb_borrow,live,BitVec.add_assoc]
  refine ⟨?_,?_,?_,rfl,rfl,?_,rfl⟩
  all_goals try simp (config := {decide := true}) [limbs,delta,subLimbs,Regs.get_set_ne,
    sbb_borrow]
  intro r h
  simp [Regs.get_set_ne,Ne.symm h]

structure LowChoice (s t : Cpu) : Prop where
  words : limbs t = if s.flags.cf then delta s else limbs s
  pc : t.rip = s.rip + 16#64
  memory : t.mem = s.mem
  regs : ∀ r, r ≠ .r8 → r ≠ .r9 → r ≠ .r10 → r ≠ .r11 → t.regs.get r = s.regs.get r
  live : t.ms = none

theorem choose_low (s : Cpu) (live : s.ms = none) : LowChoice s (runOps chooseLow s) := by
  simp only [chooseLow, runOps, List.foldl_cons, List.foldl_nil]
  simp (config := {decide := true}) [X86.step, Cpu.stopped, live,
    Cpu.readOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Regs.get_set_ne,
    Cc.eval, Value.writeView, BitVec.add_assoc]
  refine ⟨?_, rfl, rfl, ?_, rfl⟩
  · cases s.flags.cf <;> simp (config := {decide := true}) [limbs, delta, Regs.get_set_ne, Regs.get_set_same]
  · intro r a b c d
    simp [Regs.get_set_ne,Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d]

structure Low (s t : Cpu) : Prop where
  words : limbs t = lowWords (limbs s)
  pc : t.rip = s.rip + 64#64
  memory : t.mem = s.mem
  regs : ∀ r, r ≠ .rax → r ≠ .rdx → r ≠ .rcx → r ≠ .rsi → r ≠ .rdi →
    r ≠ .r8 → r ≠ .r9 → r ≠ .r10 → r ≠ .r11 → t.regs.get r = s.regs.get r
  live : t.ms = none

attribute [local irreducible] runOps

theorem low_effect (s : Cpu) (live : s.ms = none) (table : modulusWordsAt s = orderWords) :
    Low s (runOps normalize s) := by
  have a := negate_effect s live
  have b := compare_scalar _ a.live
  have c := choose_low _ b.live
  rw [normalize,execute_append,execute_append]
  refine ⟨?_,?_,c.memory.trans (b.memory.trans a.memory),?_,c.live⟩
  · rw [c.words,b.flag,b.negated,b.old,a.old,a.words,table]; rfl
  · rw [c.pc,b.pc,a.pc]; simp [BitVec.add_assoc]
  · intro r ax dx cx si di i j k l
    exact (c.regs r i j k l).trans ((b.regs r di).trans (a.regs r ax dx cx si))

theorem low_public {s t : Cpu} (pc : s.rip = t.rip)
    (base : s.regs.get .r15 = t.regs.get .r15) (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace normalize s = parentTrace normalize t := by
  simp (config := {decide := true}) [normalize, negateScalar, compareScalar, chooseLow, parentTrace, observes,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, X86.step, Cpu.stopped, liveS,
    liveT, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    BitVec.add_assoc, fromReg, pc, base, Ea.addr, Ea.offset, Regs.get_set_ne]


end Crypto.Secp256k1.Sign.X86_64
