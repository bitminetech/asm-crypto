import Proofs.Secp256k1Sign.Code
import Proofs.Secp256k1Sign.Operand
import Proofs.Secp256k1Sign.X86Compare
import Proofs.Secp256k1ECDH.X86GateEntry
import Proofs.X25519Invert.X86ExponentBranch

namespace Crypto.Secp256k1.Sign.X86_64
open Crypto.Secp256k1.PublicKey (valid orderWords limbOr accept_limbs)
open ECDH.X86_64 (combine)
open Crypto.P256.ModAdd.X86_64 (step_sbb_operand)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.P256.PointLoad.X86_64 (limbs)
open Crypto.BlsSecretKey.X86_64 (or_word_effect)

set_option maxRecDepth 15000
set_option maxHeartbeats 3000000


def span (os : SignImage.X86_64.System) (start count : Nat) : List Instr :=
  ((((SignImage.X86_64.instructions os).drop start).take count).mapM decodeChunk).getD []

def borrowMask : Instr := ⟨.bin .sbb .q (.reg .rdx) (.reg .rdx), 3⟩
def testMask : Instr := ⟨.bin .and .q (.reg .rcx) (.reg .rdx), 3⟩
def rejectStatus : Instr := ⟨.mov .d (.reg .rax) (.imm 4), 5⟩
def rejectGate : Instr := ⟨.jcc .e 0x846#64, 6⟩

def finish := [testMask, rejectStatus, rejectGate]
def gate := ((compareModulus ++ [borrowMask]) ++ combine) ++ finish

theorem gate_bytes (os) : span os 18 16 = gate := by cases os <;> decide +kernel
theorem nonce_compare_bytes (os) : span os 233 8 = compareModulus := by cases os <;> decide +kernel

private def seed (s : Cpu) : Cpu :=
  {s with regs := s.regs.set .rcx (s.regs.get .r8), rip := s.rip + 3#64}

private theorem seed_effect (s : Cpu) (live : s.ms = none) :
    X86.step ⟨.mov .q (.reg .rcx) (.reg .r8), 3⟩ s = seed s := by
  simp [seed, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Value.writeView]

structure Combined (s t : Cpu) : Prop where
  value : t.regs.get .rcx = limbOr (limbs s)
  memory : t.mem = s.mem
  regs : ∀ r, r ≠ .rcx → t.regs.get r = s.regs.get r
  pc : t.rip = s.rip + 12#64
  live : t.ms = none

private def orState (s : Cpu) (src : GPR) : Cpu :=
  let value := s.regs.get .rcx ||| s.regs.get src
  {s with
    regs := s.regs.set .rcx value
    flags := Flags.logic .q value (s.oracle.bits s.oracle.cursor) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor + 1}
    rip := s.rip + 3#64}

set_option linter.unusedSimpArgs false in
theorem combine_effect (s : Cpu) (live : s.ms = none) : Combined s (execute combine s) := by
  let a := seed s
  let b := orState a .r9
  let c := orState b .r10
  have shape : execute combine s = orState c .r11 := by
    simp only [combine, execute, List.foldl_cons, List.foldl_nil, seed_effect _ live]
    have second : X86.step ⟨.bin .or .q (.reg .rcx) (.reg .r9), 3⟩ a = b :=
      or_word_effect a .rcx .r9 3 (show a.ms = none from live)
    have third : X86.step ⟨.bin .or .q (.reg .rcx) (.reg .r10), 3⟩ b = c :=
      or_word_effect b .rcx .r10 3 (show b.ms = none from live)
    have fourth : X86.step ⟨.bin .or .q (.reg .rcx) (.reg .r11), 3⟩ c = orState c .r11 :=
      or_word_effect c .rcx .r11 3 (show c.ms = none from live)
    change X86.step _ (X86.step _ (X86.step _ a)) = _
    rw [second, third, fourth]
  rw [shape]
  refine ⟨?_, rfl, ?_, ?_, live⟩
  · simp (config := {decide := true}) [a, b, c, orState, seed, limbOr, limbs, Regs.get_set_ne,
      Regs.get_set_same]
  · intro r away
    simp [a, b, c, orState, seed, Regs.get_set_ne, away.symm]
  · simp only [a, b, c, orState, seed, BitVec.add_assoc]
    rfl


structure Borrowed (s t : Cpu) : Prop where
  value : t.regs.get .rdx = if s.flags.cf then (-1#64) else 0
  memory : t.mem = s.mem
  regs : ∀ r, r ≠ .rdx → t.regs.get r = s.regs.get r
  pc : t.rip = s.rip + 3#64
  live : t.ms = none

theorem borrow_effect (s : Cpu) (live : s.ms = none) :
    Borrowed s (execute [borrowMask] s) := by
  change Borrowed s (X86.step borrowMask s)
  rw [borrowMask, step_sbb_operand _ _ _ _ live rfl]
  constructor
  all_goals try intro r away
  all_goals
    simp [Cpu.readOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Regs.get_set_same,
      Regs.get_set_ne, live]
  · have complement (x : Val) : x.toNat + (18446744073709551615 - x.toNat) = 18446744073709551615 := by
      have := x.isLt
      omega
    cases s.flags.cf <;> simp [Crypto.P256.ModAdd.subWord, Crypto.Poly1305.addWord, complement]
  · simp [Regs.get_set_ne, Ne.symm away]

private def tested (s : Cpu) : Cpu :=
  let v := s.regs.get .rcx &&& s.regs.get .rdx
  {s with
    regs := s.regs.set .rcx v
    flags := Flags.logic .q v s.oracle.draw.1 s.flags
    oracle := s.oracle.draw.2
    rip := s.rip + 3#64}

private theorem test_effect (s : Cpu) (live : s.ms = none) : X86.step testMask s = tested s := by
  simp [testMask, tested, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Operand.locked, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
    Cpu.undefBit]

private def marked (s : Cpu) : Cpu :=
  {s with regs := s.regs.set .rax 4#64, rip := s.rip + 5#64}

private theorem status_effect (s : Cpu) (live : s.ms = none) :
    X86.step rejectStatus s = marked s := by
  simp [marked, rejectStatus, X86.step, Cpu.stopped, live, Op.lockIllegal, Operand.locked,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
    Value.writeView, Value.trunc, Size.mask, Size.bits]

structure Branched (s t : Cpu) : Prop where
  pc : t.rip = s.rip + (if (s.regs.get .rcx &&& s.regs.get .rdx) = 0#64 then 0x854#64 else 14#64)
  status : t.regs.get .rax = 4#64
  memory : t.mem = s.mem
  regs : ∀ r, r ≠ .rax → r ≠ .rcx → t.regs.get r = s.regs.get r
  live : t.ms = none

theorem branch_effect (s : Cpu) (live : s.ms = none)
    (canonicalTarget : canonical (s.rip + 0x854#64) = true) :
    Branched s (execute finish s) := by
  let t := marked (tested s)
  have folded : execute finish s = X86.step rejectGate t := by
    change X86.step rejectGate (X86.step rejectStatus (X86.step testMask s)) = _
    rw [test_effect _ live, status_effect _ (show (tested s).ms = none from live)]
  have place : t.rip + 6#64 + 0x846#64 = s.rip + 0x854#64 := by
    simp only [t, marked, tested, BitVec.add_assoc]
    rfl
  rw [folded, rejectGate, step_jcc _ _ (show t.ms = none from live) (by intro _; rwa [place])]
  refine ⟨?_, ?_, rfl, ?_, live⟩
  · simp [Cc.eval, t, marked, tested, Flags.logic, Flags.fromResult, Value.isZero, BitVec.add_assoc]
    split <;> rfl
  · simp only [t, marked, Regs.get_set_same]
  · intro r a c
    simp only [t, marked, tested, Regs.get_set_ne _ _ _ _ a.symm, Regs.get_set_ne _ _ _ _ c.symm]


structure Tested (s t : Cpu) : Prop where
  pc : t.rip = s.rip + (if valid (limbs s).value then 56#64 else 0x87e#64)
  status : t.regs.get .rax = 4#64
  memory : t.mem = s.mem
  saved : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → t.regs.get r = s.regs.get r
  live : t.ms = none

theorem test_scalar (s : Cpu) (live : s.ms = none) (table : modulusWordsAt s = orderWords)
    (target : canonical (s.rip + 0x87e#64) = true) :
    Tested s (execute gate s) := by
  let a := execute compareModulus s
  let b := execute [borrowMask] a
  let c := execute combine b
  have cmp : Comparison s a := compare_effect s live
  have bm : Borrowed a b := borrow_effect a cmp.live
  have co : Combined b c := combine_effect b bm.live
  have next : c.rip = s.rip + 42#64 := by
    rw [co.pc, bm.pc, cmp.pc]; simp [BitVec.add_assoc]
  have br := branch_effect c co.live (by rw [next, BitVec.add_assoc]; exact target)
  have same : limbs b = limbs s := by
    simp (config := {decide := true}) [limbs, bm.regs, cmp.saved]
  have zero : (c.regs.get .rcx &&& c.regs.get .rdx) = 0#64 ↔ valid (limbs s).value = false := by
    rw [co.value, same, co.regs _ (by decide), bm.value, cmp.borrow, table, ← accept_limbs]
    cases (Crypto.P256.ModAdd.subLimbs (limbs s) orderWords).2 <;> simp
    have mask (x : Val) : x &&& 18446744073709551615#64 = x := by bv_kernel
    rw [mask]
  rw [gate, execute_append, execute_append, execute_append]
  change Tested s (execute finish c)
  refine ⟨?_, br.status, br.memory.trans (co.memory.trans (bm.memory.trans cmp.memory)), ?_, br.live⟩
  · simp only [br.pc, zero, next]
    cases valid (limbs s).value <;> simp [BitVec.add_assoc]
  · intro r ax cx dx
    rw [br.regs r ax cx, co.regs r cx, bm.regs r dx, cmp.saved r ax]

end Crypto.Secp256k1.Sign.X86_64
