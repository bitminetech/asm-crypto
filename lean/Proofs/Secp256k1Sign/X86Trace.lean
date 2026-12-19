import Proofs.Secp256k1ECDH.X86Replay
import Proofs.Secp256k1Sign.X86Gate

namespace Crypto.Secp256k1.Sign.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open ECDH.X86_64 (parentTrace trace_append observes combine)
open Crypto.P256.PointLoad.X86_64 (limbs)
open Crypto.Secp256k1.PublicKey (valid orderWords)

set_option maxRecDepth 23000
set_option maxHeartbeats 6000000

theorem compare_word_public {s t : Cpu} (carried : Bool) (reg : GPR) (off : Val)
    (pc : s.rip = t.rip) (table : s.regs.get .r15 = t.regs.get .r15)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace (compareWord carried reg off) s = parentTrace (compareWord carried reg off) t := by
  cases carried <;> simp [compareWord, parentTrace, observes,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    Crypto.ChaCha20.X86_64.fromReg, Ea.addr, Ea.offset, X86.step, Cpu.stopped,
    liveS, liveT, Op.lockIllegal, Operand.locked, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip,
    Regs.get_set_ne, pc, table]

def compareWords : List (Bool × GPR × Val) → List Instr
  | [] => []
  | (carry, reg, off) :: tail => compareWord carry reg off ++ compareWords tail

theorem compare_words_public (words : List (Bool × GPR × Val)) {s t : Cpu}
    (pc : s.rip = t.rip) (table : s.regs.get .r15 = t.regs.get .r15)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace (compareWords words) s = parentTrace (compareWords words) t := by
  induction words generalizing s t with
  | nil => rfl
  | cons word tail ih =>
    obtain ⟨carry, reg, off⟩ := word
    have a := word_compare carry reg off s liveS
    have b := word_compare carry reg off t liveT
    have nextPC : (execute (compareWord carry reg off) s).rip = (execute (compareWord carry reg off) t).rip := by
      rw [a.pc, b.pc, pc]
    have nextTable : (execute (compareWord carry reg off) s).regs.get .r15 =
        (execute (compareWord carry reg off) t).regs.get .r15 := by
      rw [a.saved .r15 (by decide), b.saved .r15 (by decide), table]
    simp only [compareWords, trace_append]
    rw [compare_word_public carry reg off pc table liveS liveT,
      ih nextPC nextTable a.live b.live]

theorem compare_modulus_public {s t : Cpu} (pc : s.rip = t.rip)
    (table : s.regs.get .r15 = t.regs.get .r15) (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace compareModulus s = parentTrace compareModulus t := by
  have shape : compareModulus = compareWords [(false, .r8, 0), (true, .r9, 8), (true, .r10, 16), (true, .r11, 24)] := by
    simp [compareModulus, compareWords, List.append_assoc]
  rw [shape]
  exact compare_words_public _ pc table liveS liveT


private theorem gate_tail_public {s t : Cpu} (pc : s.rip = t.rip)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace ([borrowMask] ++ combine ++ finish) s =
      parentTrace ([borrowMask] ++ combine ++ finish) t := by
  simp [borrowMask, combine, finish, testMask, rejectStatus, rejectGate,
    parentTrace, observes, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, X86.step, Cpu.stopped, liveS, liveT, Op.lockIllegal,
    Operand.locked, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, BitVec.add_assoc, pc]

theorem gate_public {s t : Cpu} (pc : s.rip = t.rip)
    (base : s.regs.get .r15 = t.regs.get .r15) (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace gate s = parentTrace gate t := by
  have a := compare_effect s liveS
  have b := compare_effect t liveT
  have same : (execute compareModulus s).rip = (execute compareModulus t).rip := by rw [a.pc,b.pc,pc]
  have shape : gate = compareModulus ++ ([borrowMask] ++ combine ++ finish) := by
    simp only [gate, List.append_assoc]
  rw [shape, trace_append _ _ s, trace_append _ _ t, compare_modulus_public pc base liveS liveT,
    gate_tail_public same a.live b.live]

theorem gate_outcome_public {s t : Cpu} (pc : s.rip = t.rip)
    (base : s.regs.get .r15 = t.regs.get .r15) (liveS : s.ms = none) (liveT : t.ms = none)
    (tableS : modulusWordsAt s = orderWords) (tableT : modulusWordsAt t = orderWords)
    (target : canonical (s.rip + 0x87e#64) = true)
    (same : valid (limbs s).value = valid (limbs t).value) :
    parentTrace gate s = parentTrace gate t ∧ (execute gate s).rip = (execute gate t).rip := by
  refine ⟨gate_public pc base liveS liveT, ?_⟩
  rw [(test_scalar s liveS tableS target).pc, (test_scalar t liveT tableT (pc ▸ target)).pc, pc, same]

end Crypto.Secp256k1.Sign.X86_64
