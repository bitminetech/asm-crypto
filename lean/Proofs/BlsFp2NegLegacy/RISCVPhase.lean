import Proofs.BlsFp2NegLegacy.Memory
import Proofs.BlsFp2NegLegacy.RISCVPrepare
import Proofs.BlsFpNeg.RISCV64StandardGeneric
import Proofs.AES128CTR.RISCV64RegisterFrame

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
namespace Crypto.BlsFp2NegLegacy.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.AES128CTR.RISCV64 (runDecoded run_keeps_register)
open Crypto.BlsFpNeg (modulusWords modulus)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords)
open Crypto.BlsFpNeg.RISCV64.Standard (entryMoves prefix_effect memoryWords riscvModulusOffset)
open Crypto.BlsFpNeg.RISCV64.Standard.Actual (entry_serial genericCode generic_effect)
open Crypto.BlsFp12Conjugate (copiedRegion)

def site (high : Bool) : Int := if high then 96 else 60
def callee (pc : Addr) := pc + BitVec.ofInt 64 riscvReferenceDelta
def pool (pc : Addr) := callee pc + BitVec.ofNat 64 Crypto.BlsFpNeg.StandardImage.riscvModulusOffset
def result (high : Bool) (s : CPU) := s.reg 9#5 + offset high
def invoke (high : Bool) (s : CPU) := (call (site high)).step (prepared high s)
def returned (high : Bool) (s : CPU) := runDecoded genericCode (invoke high s)

theorem dispatch_reg (high : Bool) (s : CPU) (r : Reg) (away : r ≠ 1#5) :
    (invoke high s).reg r = (prepared high s).reg r := by
  let t := prepared high s
  change (t.put 1#5 (t.pc + 4#64)).reg r = t.reg r
  simp only [Crypto.RISCV64.reg_put, if_neg away]
  split
  · rename_i zero
    rw [zero, Crypto.RISCV64.reg_zero]
  · rfl

private def kept (r : Reg) := [2#5, 9#5, 18#5].contains r

theorem saved (high : Bool) (s : CPU) (r : Reg) (h : kept r = true) :
    (returned high s).reg r = (invoke high s).reg r := by
  have checked : genericCode.all (fun op => op.registerTarget.all (fun q => !(kept q))) = true := by
    decide +kernel
  apply run_keeps_register
  intro op member hit
  have good := List.all_eq_true.mp checked op member
  rw [hit] at good
  simp [h] at good

structure Preconditions (high : Bool) (base other : Addr) (s : CPU) : Prop where
  pc : s.pc = base + (if high then 64#64 else 32#64)
  scratch : (copiedRegion (s.reg 2#5) 6).Valid
  input : (copiedRegion (operand high s) 6).Valid
  output : (Region.mk (result high s) 48).Valid
  otherValid : (Region.mk other 48).Valid
  poolValid : (Region.mk (pool base) 48).Valid
  separate : (copiedRegion (s.reg 2#5) 6).Disjoint (copiedRegion (operand high s) 6)
  scratchOther : (copiedRegion (s.reg 2#5) 6).Disjoint (Region.mk other 48)
  scratchPool : (copiedRegion (s.reg 2#5) 6).Disjoint (Region.mk (pool base) 48)
  outputPool : (Region.mk (result high s) 48).Disjoint (Region.mk (pool base) 48)
  constant : readWords s.mem (pool base) = modulusWords
  bound : (readWords s.mem (operand high s)).value < modulus

theorem phase_effect (high : Bool) (base other : Addr) (s : CPU)
    (h : Preconditions high base other s) :
    Phase s.mem (invoke high s).mem (returned high s).mem (s.reg 2#5)
      (operand high s) (result high s) other ∧
    (returned high s).pc = (base + (if high then 100#64 else 64#64)) &&& ~~~(1#64) ∧
    (returned high s).reg 2#5 = s.reg 2#5 ∧ (returned high s).reg 9#5 = s.reg 9#5 ∧
    (returned high s).reg 18#5 = s.reg 18#5 := by
  let t := invoke high s
  have prep := prepare_effect high s h.scratch h.input h.separate
  have input : t.reg 10#5 = s.reg 2#5 := (dispatch_reg high s _ (by decide)).trans prep.input
  have dst : t.reg 11#5 = result high s := (dispatch_reg high s _ (by decide)).trans prep.output
  have mem : t.mem = _ := prep.memory
  have pc : t.pc = callee base := by
    change (prepared high s).pc + BitVec.ofInt 64 (riscvReferenceDelta - site high) = _
    rw [prep.pc, h.pc, BitVec.add_assoc, BitVec.add_assoc]
    cases high <;> rfl
  have link : t.reg 1#5 = base + (if high then 100#64 else 64#64) := by
    change ((prepared high s).put 1#5 ((prepared high s).pc + 4#64)).reg 1#5 = _
    rw [Crypto.RISCV64.reg_put, if_neg (by decide), if_pos rfl, prep.pc, h.pc,
      BitVec.add_assoc, BitVec.add_assoc]
    cases high <;> rfl
  have read : readWords t.mem (s.reg 2#5) = readWords s.mem (operand high s) := by
    rw [mem, read_copy]
  have valid : (memoryWords t (t.reg 10#5)).value < modulus := by
    change (readWords t.mem (t.reg 10#5)).value < _
    rw [input, read]
    exact h.bound
  let start := Crypto.Poly1305.RISCV64.execute entryMoves t
  obtain ⟨out, _, _, _, m, cursor⟩ := prefix_effect t
  have tableAt : start.pc + BitVec.ofNat 64 riscvModulusOffset = pool base := by
    rw [cursor, pc, BitVec.add_assoc]
    rfl
  have constant : readWords t.mem (pool base) = modulusWords := by
    rw [mem, copy_preserves _ _ _ _ h.scratch h.poolValid h.scratchPool, h.constant]
  have fact := entry_serial t (by
    rw [tableAt]
    change readWords start.mem (pool base) = _
    rw [m, constant]) valid (by rw [out, dst]; exact h.output)
    (by rw [tableAt]; exact h.poolValid) (by rw [out, dst, tableAt]; exact h.outputPool)
  have eq : returned high s = Crypto.Poly1305.RISCV64.execute
      Crypto.BlsFpNeg.RISCV64.Standard.Actual.fullCode t := generic_effect t
  refine ⟨⟨read, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · change readWords t.mem other = _
    rw [mem, copy_preserves _ _ _ _ h.scratch h.otherValid h.scratchOther]
  · rw [eq, fact.1, dst, input]
    rfl
  · rw [eq, fact.2.1, link]
  · exact (saved high s _ (by decide)).trans ((dispatch_reg high s _ (by decide)).trans prep.stack)
  · exact (saved high s _ (by decide)).trans ((dispatch_reg high s _ (by decide)).trans prep.savedResult)
  · exact (saved high s _ (by decide)).trans ((dispatch_reg high s _ (by decide)).trans prep.savedInput)

#print axioms phase_effect

end Crypto.BlsFp2NegLegacy.RISCV64
