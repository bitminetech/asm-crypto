import Proofs.BlsG1Add.X86SelectEffect
import Proofs.BlsG1Add.Predicates

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5500000

namespace Crypto.BlsG1Add.Standard.X86_64.ADX

open Crypto.BlsG1Add
open Crypto.BlsG1Add.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.Poly1305.X86_64 (execute_append)

def readAt (r : GPR) : X86.Operand := .mem (fromReg r 0)

def scanCompare : List Instr :=
  [⟨.mov .q (.reg .r8) (readAt .rcx),3⟩, ⟨.bin .xor .q (.reg .r8) (readAt .rdx),3⟩,
   ⟨.bin .or .q (.reg .rax) (.reg .r8),3⟩,
   ⟨.lea .q .rcx (fromReg .rcx 8),4⟩, ⟨.lea .q .rdx (fromReg .rdx 8),4⟩]

def scanZero : List Instr :=
  [⟨.bin .or .q (.reg .rax) (readAt .rcx),3⟩, ⟨.lea .q .rcx (fromReg .rcx 8),4⟩]

def scanner (compare : Bool) := if compare then scanCompare else scanZero

def scannedWord (compare : Bool) (s : Cpu) : Val :=
  s.mem.readSize .q (s.regs.get .rcx) ^^^
    (if compare then s.mem.readSize .q (s.regs.get .rdx) else 0#64)

structure ScanEffect (compare : Bool) (s t : Cpu) : Prop where
  memory : t.mem = s.mem
  accumulator : t.regs.get .rax = s.regs.get .rax ||| scannedWord compare s
  left : t.regs.get .rcx = s.regs.get .rcx + 8#64
  right : t.regs.get .rdx = s.regs.get .rdx + (if compare then 8#64 else 0#64)
  stable : ∀ r : GPR, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ .r8 → t.regs.get r = s.regs.get r
  live : t.ms = none
  pc : t.rip = s.rip + (if compare then 17#64 else 7#64)

theorem scan_load (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .q (.reg .r8) (readAt .rcx),3⟩ s =
      {s with regs := s.regs.set .r8 (s.mem.readSize .q (s.regs.get .rcx)), rip := s.rip+3#64} := by
  simp [readAt,fromReg,Op.lockIllegal,X86.Operand.locked,step,Cpu.stopped,live,Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.getReg,
    Cpu.setReg,Cpu.setRip,wellFormed2,X86.Operand.isMem,Ea.addr,Ea.offset,Value.writeView_q]

def logicState (s : Cpu) (r : GPR) (v : Val) : Cpu :=
  {s with
    regs := s.regs.set r v
    rip := s.rip+3#64
    flags := Flags.logic .q v (s.oracle.bits s.oracle.cursor) s.flags
    oracle := s.oracle.draw.2}

theorem scan_xor (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .xor .q (.reg .r8) (readAt .rdx),3⟩ s =
      logicState s .r8 (s.regs.get .r8 ^^^ s.mem.readSize .q (s.regs.get .rdx)) := by
  simp [readAt,fromReg,Op.lockIllegal,X86.Operand.locked,step,Cpu.stopped,live,Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.getReg,
    Cpu.setReg,Cpu.setRip,wellFormed2,X86.Operand.isMem,Ea.addr,Ea.offset,Value.writeView_q,Value.trunc_q,
    logicState,Cpu.undefBit,Cpu.setFlags]

theorem scan_or (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .or .q (.reg .rax) (.reg .r8),3⟩ s =
      logicState s .rax (s.regs.get .rax ||| s.regs.get .r8) := by
  simp [step,Op.lockIllegal,X86.Operand.locked,Cpu.stopped,live,Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setRip,
    wellFormed2,X86.Operand.isMem,Value.writeView_q,Value.trunc_q,logicState,Cpu.undefBit,Cpu.setFlags]

theorem scan_or_memory (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .or .q (.reg .rax) (readAt .rcx),3⟩ s =
      logicState s .rax (s.regs.get .rax ||| s.mem.readSize .q (s.regs.get .rcx)) := by
  simp [readAt,fromReg,Op.lockIllegal,X86.Operand.locked,step,Cpu.stopped,live,Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.getReg,
    Cpu.setReg,Cpu.setRip,wellFormed2,X86.Operand.isMem,Ea.addr,Ea.offset,Value.writeView_q,Value.trunc_q,
    logicState,Cpu.undefBit,Cpu.setFlags]

private theorem scan_yes (s : Cpu) (live : s.ms = none) :
    ScanEffect true s (execute scanCompare s) := by
  change ScanEffect true s
    (step ⟨.lea .q .rdx (fromReg .rdx 8),4⟩
      (step ⟨.lea .q .rcx (fromReg .rcx 8),4⟩
        (step ⟨.bin .or .q (.reg .rax) (.reg .r8),3⟩
          (step ⟨.bin .xor .q (.reg .r8) (readAt .rdx),3⟩
            (step ⟨.mov .q (.reg .r8) (readAt .rcx),3⟩ s)))))
  simp (disch := simp only [logicState,live]) only [scan_load, scan_or, scan_xor, lea_reg]
  constructor
  all_goals try intro r a b c d
  all_goals
    simp only [scannedWord, logicState, if_true, Regs.get_set_same, live, BitVec.add_assoc]
  all_goals
    first
    | rfl
    | solve | simp (config := {decide := true}) [Regs.get_set_ne, Ne.symm a, Ne.symm b, Ne.symm c, Ne.symm d]
    | solve | simp (config := {decide := true}) [Regs.get_set_ne]

private theorem scan_no (s : Cpu) (live : s.ms = none) :
    ScanEffect false s (execute scanZero s) := by
  change ScanEffect false s (step ⟨.lea .q .rcx (fromReg .rcx 8),4⟩
    (step ⟨.bin .or .q (.reg .rax) (readAt .rcx),3⟩ s))
  simp (disch := simp only [logicState,live]) only [scan_or_memory, lea_reg]
  constructor
  all_goals try intro r a b c d
  all_goals
    simp only [scannedWord, logicState, Bool.false_eq_true, if_false, Regs.get_set_same, live,
      BitVec.add_assoc, BitVec.xor_zero, BitVec.add_zero]
  all_goals
    first
    | rfl
    | solve | simp (config := {decide := true}) [Regs.get_set_ne, Ne.symm a, Ne.symm b]
    | solve | simp (config := {decide := true}) [Regs.get_set_ne]

theorem scan_effect (compare : Bool) (s : Cpu) (live : s.ms = none) :
    ScanEffect compare s (execute (scanner compare) s) := by
  cases compare
  · exact scan_no s live
  · exact scan_yes s live

def repeatScan (compare : Bool) : Nat → List Instr
  | 0 => []
  | n+1 => repeatScan compare n ++ scanner compare

def scanPrefix (compare : Bool) (s : Cpu) : Nat → Val
  | 0 => s.regs.get .rax
  | n+1 =>
    let off := BitVec.ofNat 64 (8 * n)
    let x := s.mem.readSize .q (s.regs.get .rcx+off)
    let y := if compare then s.mem.readSize .q (s.regs.get .rdx+off) else 0#64
    scanPrefix compare s n ||| (x ^^^ y)

structure ScanFacts (compare : Bool) (s t : Cpu) (n : Nat) : Prop where
  memory : t.mem = s.mem
  accumulator : t.regs.get .rax = scanPrefix compare s n
  left : t.regs.get .rcx = s.regs.get .rcx + BitVec.ofNat 64 (8 * n)
  right : t.regs.get .rdx = s.regs.get .rdx + (if compare then BitVec.ofNat 64 (8 * n) else 0#64)
  stable : ∀ r : GPR, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ .r8 → t.regs.get r = s.regs.get r
  live : t.ms = none
  pc : t.rip = s.rip + BitVec.ofNat 64 ((if compare then 17 else 7)*n)

theorem scan_facts (compare : Bool) (s : Cpu) (live : s.ms = none) (n : Nat) :
    ScanFacts compare s (execute (repeatScan compare n) s) n := by
  induction n with
  | zero => exact ⟨rfl,rfl,by simp [repeatScan,execute],by cases compare <;> simp [repeatScan,execute],
      fun _ _ _ _ _ => rfl,live,by simp [repeatScan,execute]⟩
  | succ k ih =>
    let t := execute (repeatScan compare k) s
    have old : ScanFacts compare s t k := ih
    have next := scan_effect compare t old.live
    rw [repeatScan,execute_append]
    refine ⟨next.memory.trans old.memory, ?_, ?_, ?_,
      fun r a b c d => (next.stable r a b c d).trans (old.stable r a b c d),next.live,?_⟩
    · rw [next.accumulator,old.accumulator,scannedWord,old.left,old.right,old.memory,scanPrefix]
      cases compare <;> rfl
    · rw [next.left,old.left,BitVec.add_assoc,show 8#64 = BitVec.ofNat 64 8 from rfl,← BitVec.ofNat_add]
      congr 2
    · rw [next.right,old.right]
      cases compare
      · simp
      · simp only [if_true]
        rw [BitVec.add_assoc,show 8#64 = BitVec.ofNat 64 8 from rfl,← BitVec.ofNat_add]
        congr 2
    · rw [next.pc,old.pc]
      cases compare <;>
        simp only [Bool.false_eq_true,if_false,if_true,BitVec.add_assoc,Nat.mul_succ,BitVec.ofNat_add] <;> rfl

theorem exact_scan_sites :
    (selectorAfter 52 selector).take (repeatScan true 6).length = repeatScan true 6 ∧
    (selectorAfter 180 selector).take (repeatScan true 6).length = repeatScan true 6 ∧
    (selectorAfter 301 selector).take (repeatScan false 6).length = repeatScan false 6 ∧
    (selectorAfter 362 selector).take (repeatScan false 6).length = repeatScan false 6 := by
  decide +kernel

end Crypto.BlsG1Add.Standard.X86_64.ADX
