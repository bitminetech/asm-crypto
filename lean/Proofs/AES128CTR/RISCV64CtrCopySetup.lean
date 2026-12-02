import Proofs.AES128CTR.RISCV64CtrCipher
import Proofs.AES128CTR.RISCV64Xor

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Reg)

private def scalar (op : Crypto.RISCV64.Op) (width : Nat) : Op := .core (Crypto.Poly1305.RISCV64.scalar op width)

def ctrCopyPrepare : List Op := [scalar (.addi 5 0 64) 4, scalar (.add 6 0 20) 2]
def ctrCopySelect : Op := scalar (.branch .ltu 20 5 6#64) 4
def ctrCopyCap : Op := scalar (.add 6 0 5) 2
def ctrCopyReduce : List Op := [.core (.core (.core (.sub 20 20 6))), scalar (.add 7 0 2) 2]

theorem ctr_copy_setup_bound :
    ((ctrXorInstructions.drop 115).take 6).mapM decodeChunk =
      some (ctrCopyPrepare ++ [ctrCopySelect, ctrCopyCap] ++ ctrCopyReduce) := by
  decide +kernel

def ctrCopyChoose (s : CPU) : CPU :=
  let branched := ctrCopySelect.step s
  if branched.pc = s.pc + 6#64 then branched else ctrCopyCap.step branched

def ctrCopySetup (s : CPU) : CPU := runDecoded ctrCopyReduce (ctrCopyChoose (runDecoded ctrCopyPrepare s))

def ctrChunkSize (s : CPU) : Nat := min 64 (s.reg 20#5).toNat

theorem copy_prepare_effect (s : CPU) :
    runDecoded ctrCopyPrepare s = ((s.advance 6).put 5#5 64#64).put 6#5 (s.reg 20#5) := by
  simp (config := {decide := true}) [ctrCopyPrepare, runDecoded, scalar, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put]
  simp [Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.put, BitVec.add_assoc, show s.reg 0#5 = 0#64 from rfl]

private theorem set_count_limit (s : CPU) : ctrCopyCap.step s = (s.advance 2).put 6#5 (s.reg 5#5) := by
  change (s.advance 2).put 6#5 (s.reg 0#5 + s.reg 5#5) = _
  rw [show s.reg 0#5 = 0#64 from rfl, BitVec.zero_add]

private theorem copy_choose_effect (s : CPU) (limit : s.reg 5#5 = 64#64) (count : s.reg 6#5 = s.reg 20#5) :
    ctrCopyChoose s = (s.advance 6).put 6#5 (BitVec.ofNat 64 (ctrChunkSize s)) := by
  have shape : ctrCopySelect.step s = if (s.reg 20#5).toNat < 64 then s.advance 6 else s.advance 4 := by
    change (if (s.reg 20#5).ult (s.reg 5#5) then {s with pc := s.pc + 6#64} else s.advance 4) = _
    rw [limit]
    by_cases h : (s.reg 20#5).toNat < 64 <;> simp [BitVec.ult, h, Crypto.RISCV64.CPU.advance]
  have apart : s.pc + 4#64 ≠ s.pc + 6#64 :=
    fun eq => (by decide : 4#64 ≠ 6#64) ((BitVec.add_right_inj s.pc).mp eq)
  unfold ctrCopyChoose
  rw [shape]
  by_cases short : (s.reg 20#5).toNat < 64
  · rw [if_pos short]
    simp only [Crypto.RISCV64.pc_advance]
    unfold ctrChunkSize
    rw [Nat.min_eq_right (Nat.le_of_lt short), BitVec.ofNat_toNat, ← count, ← Crypto.RISCV64.reg_advance s 6 6#5]
    have keep (before : CPU) : before.put 6#5 (before.reg 6#5) = before := by
      cases before with
      | mk pc regs mem =>
        change ({pc := pc, regs := regs.set 6 (regs[6]'(by decide)), mem := mem} : CPU) = _
        simp
    exact (keep _).symm
  · rw [if_neg short]
    simp only [Crypto.RISCV64.pc_advance, if_neg apart,
      set_count_limit, Crypto.RISCV64.reg_advance, limit, ctrChunkSize, Nat.min_eq_left (Nat.le_of_not_gt short)]
    simp [Crypto.RISCV64.CPU.advance, BitVec.add_assoc]

private theorem copy_reduce_effect (s : CPU) :
    runDecoded ctrCopyReduce s = ((s.advance 6).put 20#5 (s.reg 20#5 - s.reg 6#5)).put 7#5 (s.reg 2#5) := by
  simp (config := {decide := true}) [ctrCopyReduce, runDecoded, scalar, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put]
  simp [Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.put, BitVec.add_assoc]

set_option maxRecDepth 8192 in
theorem ctr_copy_setup_effect (base : BitVec 64) (s : CPU) (pc : s.pc = ctrXorPC base 0x178) :
    let out := ctrCopySetup s
    let count := BitVec.ofNat 64 (ctrChunkSize s)
    out.reg 6#5 = count ∧ out.reg 20#5 = s.reg 20#5 - count ∧ out.reg 7#5 = s.reg 2#5 ∧
    out.mem = s.mem ∧ out.pc = ctrXorPC base 0x18a ∧
    (∀ r : Reg, r ≠ 5#5 → r ≠ 6#5 → r ≠ 7#5 → r ≠ 20#5 → out.reg r = s.reg r) := by
  let prepared := runDecoded ctrCopyPrepare s
  have shape := copy_prepare_effect s
  have reg20 : prepared.reg 20#5 = s.reg 20#5 := by
    rw [show prepared = _ from shape]
    simp (config := {decide := true}) [Crypto.RISCV64.reg_put]
  have limit : prepared.reg 5#5 = 64#64 := by rw [show prepared = _ from shape]; simp (config := {decide := true}) [Crypto.RISCV64.reg_put]
  have count : prepared.reg 6#5 = prepared.reg 20#5 := by
    rw [reg20, show prepared = _ from shape]
    simp (config := {decide := true}) [Crypto.RISCV64.reg_put]
  have size : ctrChunkSize prepared = ctrChunkSize s := congrArg (fun w : BitVec 64 => min 64 w.toNat) reg20
  unfold ctrCopySetup
  rw [copy_reduce_effect, show ctrCopyChoose prepared = _ from copy_choose_effect prepared limit count, size, show prepared = _ from shape]
  simp (config := {decide := true}) [Crypto.RISCV64.reg_put, pc, ctr_pc_plus]
  intro r a b c d
  by_cases z : r = 0#5
  · subst r
    rfl
  · simp [z, a, b, c, d]

end Crypto.AES128CTR.RISCV64
