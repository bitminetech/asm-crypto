import Proofs.Secp256k1ECDH.X86GateEntry
import Proofs.X25519Invert.X86ExponentBranch

namespace Crypto.Secp256k1.ECDH.X86_64

open Crypto.Secp256k1.PublicKey (order valid orderWords orderWords_value limbOr limbOr_zero accept_limbs)

open X86
open Crypto.P256.ModAdd (Words subLimbs)
open Crypto.P256.PointLoad.X86_64 (limbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 15000
set_option maxHeartbeats 4000000

def borrowByte : Instr := ⟨.setcc .b (.reg .rax), 3⟩
def testBytes : Instr := ⟨.bin .test .b (.reg .rcx) (.reg .rax), 2⟩
def preserveFlags : Instr := ⟨.mov .q (.reg .rax) (.reg .rax), 3⟩
def rejectStatus : Instr := ⟨.mov .d (.reg .rax) (.imm 4), 5⟩
def rejectGate : Instr := ⟨.jcc .e 156#64, 6⟩
def branchGate : List Instr := [borrowByte, testBytes, preserveFlags, rejectStatus, rejectGate]

def gate : List Instr := (prepareGate ++ compareModulus) ++ branchGate

theorem gate_bytes : span 23 19 = gate := by decide +kernel

private def carryCopied (s : Cpu) : Cpu :=
  {s with
    regs := s.regs.set .rax (Value.writeView .b (s.regs.get .rax) (if s.flags.cf then 1 else 0))
    rip := s.rip + 3#64}

private theorem carry_effect (s : Cpu) (live : s.ms = none) : step borrowByte s = carryCopied s := by
  rw [borrowByte, step_setcc_reg .b .rax live]
  rfl

private def flagsTested (s : Cpu) : Cpu :=
  let v := Value.trunc .b (s.regs.get .rcx) &&& Value.trunc .b (s.regs.get .rax)
  {s with
    flags := Flags.logic .b v s.oracle.draw.1 s.flags
    oracle := s.oracle.draw.2
    rip := s.rip + 2#64}

private theorem test_effect (s : Cpu) (live : s.ms = none) : step testBytes s = flagsTested s := by
  simp [testBytes, flagsTested, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Operand.locked, Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit]
  congr 1
  simp only [Value.trunc]
  bv_kernel

private theorem flag_effect (s : Cpu) (live : s.ms = none) :
    step preserveFlags s = {s with regs := s.regs.set .rax (s.regs.get .rax), rip := s.rip + 3#64} := by
  simp [preserveFlags, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Value.writeView]

private theorem status_effect (s : Cpu) (live : s.ms = none) :
    step rejectStatus s = {s with regs := s.regs.set .rax 4#64, rip := s.rip + 5#64} := by
  simp only [rejectStatus, step, Cpu.stopped, live, Option.isSome_none, Op.lockIllegal, Operand.locked,
    Bool.false_or, wellFormed2, Operand.isMem, Bool.false_and, Bool.not_false, Bool.true_and, if_true,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip]
  rfl

private def marked (s : Cpu) : Cpu :=
  let t := flagsTested (carryCopied s)
  {t with regs := (t.regs.set .rax (t.regs.get .rax)).set .rax 4#64, rip := t.rip + 8#64}

theorem select_byte (s : Cpu) (b : Bool)
    (lower : Value.trunc .b (s.regs.get .rcx) = if b then 1 else 0) :
    (marked s).flags.zf = !(s.flags.cf && b) := by
  unfold marked flagsTested
  have left : Value.trunc .b ((carryCopied s).regs.get .rcx) = if b then 1 else 0 := by
    simpa only [carryCopied, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rcx)] using lower
  have right : Value.trunc .b ((carryCopied s).regs.get .rax) = if s.flags.cf then 1 else 0 := by
    simp only [carryCopied, Regs.get_set_same, low_write]
  rw [left, right]
  cases carry : s.flags.cf <;> cases b <;> rfl

structure Branched (s t : Cpu) (b : Bool) : Prop where
  pc : t.rip = s.rip + (if s.flags.cf && b then 19#64 else 175#64)
  status : t.regs.get .rax = 4#64
  memory : t.mem = s.mem
  regs : ∀ r, r ≠ .rax → t.regs.get r = s.regs.get r
  live : t.ms = none

theorem branch_effect (s : Cpu) (live : s.ms = none) (b : Bool)
    (lower : Value.trunc .b (s.regs.get .rcx) = if b then 1 else 0)
    (canonicalTarget : canonical (s.rip + 175#64) = true) :
    Branched s (execute branchGate s) b := by
  have tested : (flagsTested (carryCopied s)).ms = none := live
  have folded : execute branchGate s = step rejectGate (marked s) := by
    change step rejectGate (step rejectStatus (step preserveFlags (step testBytes (step borrowByte s)))) = _
    rw [carry_effect _ live, test_effect _ (show (carryCopied s).ms = none from live),
      flag_effect _ tested, status_effect _ (by exact tested)]
    simp only [marked, BitVec.add_assoc]
    rfl
  have place : (marked s).rip + 6#64 + 156#64 = s.rip + 175#64 := by
    simp only [marked, flagsTested, carryCopied, BitVec.add_assoc]
    rfl
  rw [folded, rejectGate, step_jcc _ _ (show (marked s).ms = none from live) (by intro _; rwa [place])]
  have condition : Cc.e.eval (marked s).flags = !(s.flags.cf && b) := select_byte s b lower
  rw [condition]
  refine ⟨?_, ?_, rfl, ?_, live⟩
  · change (if !(s.flags.cf && b) then (marked s).rip + 6#64 + 156#64 else (marked s).rip + 6#64) = _
    have next : (marked s).rip + 6#64 = s.rip + 19#64 := by
      simp only [marked, flagsTested, carryCopied, BitVec.add_assoc]
      rfl
    rw [place, next]
    cases decision : s.flags.cf && b <;> simp [decision]
  · simp only [marked, Regs.get_set_same]
  · intro r away
    simp only [marked, flagsTested, carryCopied, Regs.get_set_ne _ _ _ _ away.symm]

def orderAt (s : Cpu) : Words :=
  let p := s.rip + 0x2245#64
  ⟨s.mem.readSize .q p, s.mem.readSize .q (p + 8#64), s.mem.readSize .q (p + 16#64),
    s.mem.readSize .q (p + 24#64)⟩

structure Tested (s t : Cpu) : Prop where
  pc : t.rip = s.rip + (if valid (limbs s).value then 68#64 else 224#64)
  status : t.regs.get .rax = 4#64
  memory : t.mem = s.mem
  words : limbs t = limbs s
  stack : t.regs.get .rsp = s.regs.get .rsp
  input : t.regs.get .rbx = s.regs.get .rbx
  output : t.regs.get .rbp = s.regs.get .rbp
  live : t.ms = none

theorem test_scalar (s : Cpu) (live : s.ms = none) (table : orderAt s = orderWords)
    (canonicalTarget : canonical (s.rip + 224#64) = true) :
    Tested s (execute gate s) := by
  let p := execute prepareGate s
  let c := execute compareModulus p
  have first : Prepared s p := gate_prepared s live
  have second : Comparison p c := compare_effect p first.live
  have known : modulusWordsAt p = orderWords := by
    simpa only [modulusWordsAt, first.table, first.memory, orderAt] using table
  have compared : c.flags.cf = (subLimbs (limbs s) orderWords).2 := by
    rw [second.borrow, first.words, known]
  have value : Value.trunc .b (c.regs.get .rcx) = if (limbOr (limbs s) != 0#64) then 1 else 0 := by
    rw [second.saved _ (by decide), first.low]
    by_cases h : limbOr (limbs s) = 0#64 <;> simp [h]
  have address : c.rip + 175#64 = s.rip + 224#64 := by
    rw [second.pc, first.pc]
    simp only [BitVec.add_assoc]
    rfl
  have status := branch_effect c second.live (limbOr (limbs s) != 0#64) value (by rwa [address])
  have accepted : (c.flags.cf && (limbOr (limbs s) != 0#64)) = valid (limbs s).value := by
    rw [Bool.and_comm, compared, accept_limbs]
  have rest (r : GPR) (h : r ≠ .rax) : (execute branchGate c).regs.get r = p.regs.get r :=
    (status.regs r h).trans (second.saved r h)
  have shape : execute gate s = execute branchGate c := by
    unfold gate
    rw [execute_append, execute_append]
  rw [shape]
  refine ⟨?_, status.status, status.memory.trans (second.memory.trans first.memory), ?_,
    (rest _ (by decide)).trans first.stack, (rest _ (by decide)).trans first.input,
    (rest _ (by decide)).trans first.output, status.live⟩
  · rw [status.pc, accepted, second.pc, first.pc]
    cases valid (limbs s).value <;> simp [BitVec.add_assoc]
  · rw [← first.words]
    simp only [limbs, rest .r8 (by decide), rest .r9 (by decide), rest .r10 (by decide), rest .r11 (by decide)]

end Crypto.Secp256k1.ECDH.X86_64
