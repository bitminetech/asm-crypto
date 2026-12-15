import Proofs.Secp256k1ECDH.X86PublicOpening

namespace Crypto.Secp256k1.ECDH.X86_64

open Crypto.Secp256k1.PublicKey (order valid orderWords orderWords_value limbOr limbOr_zero accept_limbs)
open X86
open Crypto.ChaCha20.X86_64 (execute)
set_option maxRecDepth 23000
set_option maxHeartbeats 6000000

theorem prepare_gate_public {s t : Cpu} (pc : s.rip = t.rip)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace prepareGate s = parentTrace prepareGate t := by
  simp [prepareGate, combine, nonzero, locateOrder, parentTrace, observes,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, step, Cpu.stopped,
    liveS, liveT, Op.lockIllegal, Operand.locked, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Cpu.undefBit, Ea.addr, Ea.offset, BitVec.add_assoc, pc]

theorem compare_word_public {s t : Cpu} (carried : Bool) (reg : GPR) (off : Val)
    (pc : s.rip = t.rip) (table : s.regs.get .rdx = t.regs.get .rdx)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace (compareWord carried reg off) s = parentTrace (compareWord carried reg off) t := by
  cases carried <;> simp [compareWord, parentTrace, observes,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    Crypto.ChaCha20.X86_64.fromReg, Ea.addr, Ea.offset, step, Cpu.stopped,
    liveS, liveT, Op.lockIllegal, Operand.locked, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip,
    Regs.get_set_ne, pc, table]

def compareWords : List (Bool × GPR × Val) → List Instr
  | [] => []
  | (carry, reg, off) :: tail => compareWord carry reg off ++ compareWords tail

theorem compare_words_public (words : List (Bool × GPR × Val)) {s t : Cpu}
    (pc : s.rip = t.rip) (table : s.regs.get .rdx = t.regs.get .rdx)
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
    have nextTable : (execute (compareWord carry reg off) s).regs.get .rdx =
        (execute (compareWord carry reg off) t).regs.get .rdx := by
      rw [a.saved .rdx (by decide), b.saved .rdx (by decide), table]
    simp only [compareWords, trace_append]
    rw [compare_word_public carry reg off pc table liveS liveT,
      ih nextPC nextTable a.live b.live]

theorem compare_modulus_public {s t : Cpu} (pc : s.rip = t.rip)
    (table : s.regs.get .rdx = t.regs.get .rdx) (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace compareModulus s = parentTrace compareModulus t := by
  have shape : compareModulus = compareWords [(false, .r8, 0), (true, .r9, 8), (true, .r10, 16), (true, .r11, 24)] := by
    simp [compareModulus, compareWords, List.append_assoc]
  rw [shape]
  exact compare_words_public _ pc table liveS liveT

theorem branch_gate_public {s t : Cpu} (pc : s.rip = t.rip)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace branchGate s = parentTrace branchGate t := by
  simp [branchGate, borrowByte, testBytes, preserveFlags, rejectStatus, rejectGate,
    parentTrace, observes, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, step, Cpu.stopped, liveS, liveT, Op.lockIllegal,
    Operand.locked, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, BitVec.add_assoc, pc]

theorem gate_public {s t : Cpu} (pc : s.rip = t.rip)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace gate s = parentTrace gate t := by
  have a := gate_prepared s liveS
  have b := gate_prepared t liveT
  have pc1 : (execute prepareGate s).rip = (execute prepareGate t).rip := by rw [a.pc, b.pc, pc]
  have table : (execute prepareGate s).regs.get .rdx = (execute prepareGate t).regs.get .rdx := by rw [a.table, b.table, pc]
  have x := compare_effect (execute prepareGate s) a.live
  have y := compare_effect (execute prepareGate t) b.live
  simp only [gate, trace_append, Crypto.Poly1305.X86_64.execute_append]
  rw [prepare_gate_public pc liveS liveT, compare_modulus_public pc1 table a.live b.live]
  have branch : parentTrace branchGate (execute compareModulus (execute prepareGate s)) =
      parentTrace branchGate (execute compareModulus (execute prepareGate t)) := by
    apply branch_gate_public <;> first | rw [x.pc, y.pc, pc1] | exact x.live | exact y.live
  rw [branch]

end Crypto.Secp256k1.ECDH.X86_64
