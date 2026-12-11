import Proofs.X25519Invert.RISCV64TableLoaded
import Proofs.X25519Invert.RISCV64Latch

namespace Crypto.X25519.Invert.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_canWrite)
open Crypto.X25519.Mul.Standard.RISCV64 (SerialResult stackImage)

def tableCode : List Op := tablePrefix ++ [shiftLimb, maskLimb, skipProduct]
def latchCode : List Op := [decrement, continueRound]

def afterTable (s : CPU) := execute tableCode s

theorem fragments_checked : checkFragment .invert 0x38 tableCode = true ∧ checkFragment .invert 0x74 latchCode = true := by
  decide +kernel

private theorem prepare_address (s : CPU) (i : Fin 255) (index : s.reg 18#5 = BitVec.ofNat 64 i.val) :
    let t := execute (tablePrefix.take 5) s
    t.reg 6#5 = tableAddress s i.val ∧ t.mem = s.mem := by
  simp (config := {decide := true}) [execute, tablePrefix, scalar, Op.step, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put,
    Crypto.RISCV64.pc_advance, Crypto.RISCV64.pc_put, index, scaled, BitVec.add_assoc, tableAddress]

theorem table_data (s : CPU) (i : Fin 255) (index : s.reg 18#5 = BitVec.ofNat 64 i.val)
    (lease : s.mem.canRead (tableAddress s i.val) 8 = true) (aligned : (tableAddress s i.val).toNat % 8 = 0) :
    DataGrants tableCode s := by
  have shape : tableCode = tablePrefix.take 5 ++ [scalar (.load .double 6#5 6#5 0#64) 4, shiftLimb, maskLimb, skipProduct] := rfl
  rw [shape, dataGrants_append]
  have ready := prepare_address s i index
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, trivial⟩, ?_, rfl, rfl, rfl, trivial⟩
  change (Access.read ((execute (tablePrefix.take 5) s).reg 6#5 + 0#64) .double).permitted
    (execute (tablePrefix.take 5) s).mem && true = true
  simp only [Crypto.RISCV64.Access.permitted, BitVec.add_zero, ready.1, ready.2, Crypto.RISCV64.Width.bytes,
    aligned, lease, beq_self_eq_true, Bool.and_true, decide_true]

private theorem shift_mask_frame (s : CPU) :
    let ready := maskLimb.step (shiftLimb.step s)
    ready.mem = s.mem ∧ ∀ r, r ≠ 6#5 → ready.reg r = s.reg r := by
  refine ⟨rfl, ?_⟩
  intro r held
  have zero : r = 0#5 → s.reg r = 0#64 := by intro h; subst r; rfl
  simp [maskLimb, shiftLimb, Op.step, scalar, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put, held, zero]
  by_cases h : r = 0#5
  · rw [if_pos h]
    exact (zero h).symm
  · simp [h]

private theorem skip_keeps (s : CPU) (r : Reg) : (skipProduct.step s).reg r = s.reg r := by
  change (if (s.reg 6#5 == s.reg 0#5) = true then {s with pc := s.pc + 16#64} else s.advance 4).reg r = _
  split <;> rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem table_effect (s : CPU) (i : Fin 255) (index : s.reg 18#5 = BitVec.ofNat 64 i.val)
    (word : s.mem.read64 (tableAddress s i.val) = exponentWord (i.val / 64)) :
    let out := afterTable s
    out.pc = (if exponent.testBit i.val then s.pc + 32#64 else s.pc + 44#64) ∧
      out.mem = s.mem ∧ (∀ r, r ≠ 5#5 → r ≠ 6#5 → out.reg r = s.reg r) := by
  have splitCode : afterTable s = skipProduct.step (maskLimb.step (shiftLimb.step (execute tablePrefix s))) := by
    unfold afterTable tableCode execute
    rw [List.foldl_append]
    rfl
  let ready := execute tablePrefix s
  obtain ⟨pc, limb, regs, mem⟩ := table_prefix s i index
  have actualIndex : ready.reg 18#5 = BitVec.ofNat 64 i.val := (regs _ (by decide) (by decide)).trans index
  have actualWord : ready.reg 6#5 = exponentWord (i.val / 64) := limb.trans word
  obtain ⟨branch, _, memory⟩ := exponent_branch ready i actualIndex actualWord
  have same : ∀ r, r ≠ 6#5 → (skipProduct.step (maskLimb.step (shiftLimb.step ready))).reg r = ready.reg r := by
    intro r held
    exact (skip_keeps _ r).trans ((shift_mask_frame ready).2 r held)
  dsimp only
  rw [splitCode]
  refine ⟨?_, memory.trans mem, fun r h5 h6 => (same r h6).trans (regs r h5 h6)⟩
  rw [branch, show ready.pc = s.pc + 20#64 from pc]
  simp [BitVec.add_assoc]

set_option maxRecDepth 8192 in
private theorem continue_keeps (s : CPU) (r : Reg) : (continueRound.step s).reg r = s.reg r := by
  have same : (continueRound.step s).regs = s.regs := by
    change (if 0 ≤ (s.reg 18#5).toInt then {s with pc := s.pc + (-72#64)} else s.advance 4).regs = _
    by_cases h : 0 ≤ (s.reg 18#5).toInt
    · simp only [if_pos h]
    · simp only [if_neg h, CPU.advance]
  simp only [CPU.reg, same]

set_option maxRecDepth 8192 in
theorem latch_keeps (s : CPU) (r : Reg) (held : r ≠ 18#5) : (execute latchCode s).reg r = s.reg r := by
  let next := decrement.step s
  change (continueRound.step next).reg r = _
  have same : next.reg r = s.reg r := by
    change (decrement.step s).reg r = _
    rw [decrement_effect]
    by_cases hz : r = 0#5
    · subst r; rfl
    · simp [Crypto.RISCV64.reg_put, held, hz]
  exact (continue_keeps next r).trans same

end Crypto.X25519.Invert.RISCV64
