import Models.AES128GHASHImage
import Reference.AES128GHASH.Nist
import Proofs.Keccak256.ARM64Code
import Proofs.ARM64.ImportedRound
import Proofs.ARM64.ImportedOuterControl
import Proofs.ChaCha20.KernelBV

open AES128GHASH.Image

namespace AES128GHASH.ARM64

open Crypto.ARM64.Imported (runDecoded)

private def reg (n : Nat) : Arm64.Reg := .gpr (BitVec.ofNat 5 n)
private def binary (op : Arm64.LogicalOp) (d a b : Nat) : Arm64.Instr :=
  .logicalShift .W64 op (reg d) (reg a) (reg b) .LSL 0

def body : List Arm64.Instr :=
  [.bitfield .W64 .SBFM (reg 13) (reg 4) 63 63,
   .extr .W64 (reg 4) (reg 4) (reg 5) 63,
   .bitfield .W64 .UBFM (reg 5) (reg 5) 63 62,
   binary .AND 14 10 13, binary .EOR 8 8 14,
   binary .AND 14 11 13, binary .EOR 9 9 14,
   .bitfield .W64 .SBFM (reg 13) (reg 11) 0 0,
   .extr .W64 (reg 11) (reg 10) (reg 11) 1,
   .bitfield .W64 .UBFM (reg 10) (reg 10) 1 63,
   binary .AND 14 15 13, binary .EOR 10 10 14]

theorem body_decodes :
    ((arm64.filter fun (off, _) => 0x7c ≤ off && off < 0xac).map Prod.snd).mapM
      Crypto.Keccak256.ARM64.decodeChunk = some body := by
  decide +kernel

theorem reduction_load_decodes :
    ((arm64.filter fun (off, _) => off = 0x1c).map Prod.snd).mapM Crypto.Keccak256.ARM64.decodeChunk =
      some [.moveWide .W64 .MOVZ (reg 15) 0xe100#16 48] := by
  decide +kernel

def limbsState (s : Arm64.State) : LimbsState :=
  ⟨⟨s.readReg64 (reg 4), s.readReg64 (reg 5)⟩,
   ⟨s.readReg64 (reg 8), s.readReg64 (reg 9)⟩,
   ⟨s.readReg64 (reg 10), s.readReg64 (reg 11)⟩⟩

private theorem extr_left (a b : BitVec 64) :
    ((a ++ b) >>> 63).truncate 64 = (a <<< 1) ||| (b >>> 63) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  by_cases edge : i = 0
  · subst i
    simp
  · simp [hi, edge, show ¬ 63 + i < 64 by omega, show 63 + i - 64 = i - 1 by omega,
      BitVec.getLsbD_of_ge _ _ (show 64 ≤ 63 + i by omega)]

private theorem extr_right (a b : BitVec 64) :
    ((a ++ b) >>> 1).truncate 64 = (b >>> 1) ||| (a <<< 63) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  by_cases edge : i = 63
  · subst i
    simp
  · simp [hi, show 1 + i < 64 by omega, show i < 63 by omega]

private theorem asr63 (d b : BitVec 64) :
    Arm64.evalBitfield .W64 .SBFM d b 63 63 = b.sshiftRight 63 := rfl
private theorem shl1 (d b : BitVec 64) :
    Arm64.evalBitfield .W64 .UBFM d b 63 62 = b <<< 1 := rfl
private theorem shr1 (d b : BitVec 64) :
    Arm64.evalBitfield .W64 .UBFM d b 1 63 = b >>> 1 := rfl
private theorem sbfx_low (d b : BitVec 64) :
    Arm64.evalBitfield .W64 .SBFM d b 0 0 = -(b &&& 1#64) := by
  have formula : Arm64.evalBitfield .W64 .SBFM d b 0 0 =
      (b &&& 1#64) ||| ((if b.getLsbD 0 then BitVec.allOnes 64 else 0#64) &&& (~~~1#64)) := by
    rfl
  rw [formula, low_mask, BitVec.and_one_eq_setWidth_ofBool_getLsbD]
  cases b.getLsbD 0 <;> decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem body_effect (s : Arm64.State) (constant : s.readReg64 (reg 15) = 0xe100000000000000#64) :
    let out := runDecoded body s
    limbsState out = step (limbsState s) ∧ out.mem = s.mem ∧ out.sp = s.sp ∧
      out.status = s.status ∧ out.pc = s.pc + 48#64 ∧
      out.readReg64 (reg 12) = s.readReg64 (reg 12) ∧ out.readReg64 (reg 15) = s.readReg64 (reg 15) ∧
      out.readReg64 (reg 0) = s.readReg64 (reg 0) ∧ out.readReg64 (reg 1) = s.readReg64 (reg 1) ∧
      out.readReg64 (reg 2) = s.readReg64 (reg 2) ∧ out.readReg64 (reg 3) = s.readReg64 (reg 3) ∧
      out.readReg64 .x6 = s.readReg64 .x6 ∧ out.readReg64 .x7 = s.readReg64 .x7 ∧
    out.readReg64 .lr = s.readReg64 .lr := by
  have k : s.regs.regs 15#5 = 0xe100000000000000#64 := constant
  simp (config := {decide := true}) [body, binary, runDecoded, limbsState, step, shiftInput,
    selectLimbs, shiftKey, Arm64.execInstWithSvc, Arm64.execBitfield, Arm64.execLogicalShift,
    Arm64.evalLogical, Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.shiftVal, Arm64.shift64,
    Arm64.State.advancePC, reg, BitVec.add_assoc, asr63, shl1, shr1, sbfx_low, extr_left, extr_right, k]

def latch : List Arm64.Instr :=
  [.addSubImm .W64 .SUBS (reg 12) (reg 12) 1#12 false, .bCond .NE (-52#64)]

theorem latch_decodes :
    ((arm64.filter fun (off, _) => 0xac ≤ off && off < 0xb4).map Prod.snd).mapM
      Crypto.Keccak256.ARM64.decodeChunk = some latch := by decide +kernel

def remaining (s : Arm64.State) : BitVec 64 := s.readReg64 (reg 12)
def hasReduction (s : Arm64.State) : Prop := s.readReg64 (reg 15) = 0xe100000000000000#64

set_option maxRecDepth 8192 in
theorem latch_effect (s : Arm64.State) :
    let out := runDecoded latch s
    remaining out = remaining s - 1#64 ∧ limbsState out = limbsState s ∧
    out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status ∧
    (if remaining s = 1#64 then s.pc + 8#64 else s.pc - 48#64) = out.pc ∧
    out.readReg64 (reg 15) = s.readReg64 (reg 15) ∧
    out.readReg64 (reg 0) = s.readReg64 (reg 0) ∧ out.readReg64 (reg 1) = s.readReg64 (reg 1) ∧
    out.readReg64 (reg 2) = s.readReg64 (reg 2) ∧ out.readReg64 (reg 3) = s.readReg64 (reg 3) ∧
    out.readReg64 .x6 = s.readReg64 .x6 ∧ out.readReg64 .x7 = s.readReg64 .x7 ∧
    out.readReg64 .lr = s.readReg64 .lr := by
  have flag (x : BitVec 64) :
      (Arm64.AddWithCarry64 x 18446744073709551614#64 true).2.z = (x == 1#64) := by
    change ((Arm64.AddWithCarry64 x 18446744073709551614#64 true).1 == 0#64) = _
    rw [Crypto.ARM64.Imported.subtract_one]
    by_cases h : x = 1#64
    · simp [h]
    · have nonzero : x - 1#64 ≠ 0#64 := by
        intro eq
        exact h (calc
          x = x - 1#64 + 1#64 := (BitVec.sub_add_cancel _ _).symm
          _ = 1#64 := by rw [eq, BitVec.zero_add])
      simp [h, nonzero]
  simp (config := {decide := true}) [latch, remaining, limbsState, runDecoded, Arm64.execInstWithSvc,
    Arm64.execAddSubImm, Arm64.evalAddSub, Crypto.ARM64.Imported.subtract_one,
    Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.State.setPState, Arm64.ConditionHolds, Arm64.State.setPC,
    Arm64.State.advancePC, reg, Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.lr, BitVec.add_assoc, flag, BitVec.sub_eq_add_neg]
  split <;> simp_all

def cycle (s : Arm64.State) : Arm64.State := runDecoded latch (runDecoded body s)

set_option maxRecDepth 8192 in
theorem cycle_effect (s : Arm64.State) (constant : hasReduction s) :
    let out := cycle s
    remaining out = remaining s - 1#64 ∧ limbsState out = step (limbsState s) ∧
    out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status ∧
    out.pc = (if remaining s = 1#64 then s.pc + 56#64 else s.pc) ∧ hasReduction out ∧
    out.readReg64 (reg 0) = s.readReg64 (reg 0) ∧ out.readReg64 (reg 1) = s.readReg64 (reg 1) ∧
    out.readReg64 (reg 2) = s.readReg64 (reg 2) ∧ out.readReg64 (reg 3) = s.readReg64 (reg 3) ∧
    out.readReg64 .x6 = s.readReg64 .x6 ∧ out.readReg64 .x7 = s.readReg64 .x7 ∧
    out.readReg64 .lr = s.readReg64 .lr := by
  let middle := runDecoded body s
  obtain ⟨bs, bm, bstack, br, bp, bc, bk, b0, b1, b2, b3, b6, b7, bl⟩ := body_effect s constant
  obtain ⟨lc, ls, lm, lstack, lr, lp, lk, l0, l1, l2, l3, l6, l7, ll⟩ := latch_effect middle
  have count : remaining middle = remaining s := bc
  refine ⟨lc.trans (congrArg (· - 1#64) count), ls.trans bs, lm.trans bm, lstack.trans bstack,
    lr.trans br, ?_, (lk.trans bk).trans constant, l0.trans b0, l1.trans b1, l2.trans b2, l3.trans b3, l6.trans b6, l7.trans b7, ll.trans bl⟩
  change (runDecoded latch middle).pc = _
  rw [← lp, count, show middle.pc = _ from bp]
  by_cases final : remaining s = 1#64 <;> simp [final, BitVec.add_assoc, BitVec.add_sub_cancel]

def runMultiply (s : Arm64.State) : Nat → Arm64.State
  | 0 => s
  | n + 1 => cycle (runMultiply s n)

def mulSteps (s : LimbsState) : Nat → LimbsState
  | 0 => s
  | n + 1 => step (mulSteps s n)

theorem mulSteps_start (x h : Limbs) (n : Nat) :
    mulSteps ⟨x, ⟨0, 0⟩, h⟩ n = run x h n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [mulSteps, run, ih]

private theorem ofNat_sub_one (n : Nat) (positive : 0 < n) :
    BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) := by
  conv_lhs => rw [show n = (n - 1) + 1 by omega]
  simp only [BitVec.ofNat_add, BitVec.add_sub_cancel]

attribute [local irreducible] cycle

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem multiply_effect (s : Arm64.State) (constant : hasReduction s) (k n : Nat)
    (kFit : k ≤ 128) (bound : n ≤ k) (initial : remaining s = BitVec.ofNat 64 k) :
    let out := runMultiply s n
    remaining out = BitVec.ofNat 64 (k - n) ∧ limbsState out = mulSteps (limbsState s) n ∧
    out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status ∧
    out.pc = (if 0 < n ∧ n = k then s.pc + 56#64 else s.pc) ∧ hasReduction out ∧
    out.readReg64 (reg 0) = s.readReg64 (reg 0) ∧ out.readReg64 (reg 1) = s.readReg64 (reg 1) ∧
    out.readReg64 (reg 2) = s.readReg64 (reg 2) ∧ out.readReg64 (reg 3) = s.readReg64 (reg 3) ∧
    out.readReg64 .x6 = s.readReg64 .x6 ∧ out.readReg64 .x7 = s.readReg64 .x7 ∧
    out.readReg64 .lr = s.readReg64 .lr := by
  induction n with
  | zero => simp [runMultiply, mulSteps, initial, constant]
  | succ n ih =>
    let before := runMultiply s n
    obtain ⟨bc, bs, bm, bstack, br, bp, bk, b0, b1, b2, b3, b6, b7, bl⟩ := ih (by omega)
    obtain ⟨cc, cs, cm, cstack, cr, cp, ck, c0, c1, c2, c3, c6, c7, cl⟩ := cycle_effect before bk
    have count : remaining before = BitVec.ofNat 64 (k - n) := bc
    have reduced : remaining before - 1#64 = BitVec.ofNat 64 (k - (n + 1)) := by
      rw [count, ofNat_sub_one _ (by omega)]
      congr 1
    refine ⟨cc.trans reduced, cs.trans (congrArg step bs), cm.trans bm, cstack.trans bstack,
      cr.trans br, ?_, ck, c0.trans b0, c1.trans b1, c2.trans b2, c3.trans b3, c6.trans b6, c7.trans b7, cl.trans bl⟩
    have beforePC : before.pc = s.pc := by
      simpa [show ¬ (0 < n ∧ n = k) by omega] using bp
    have last : remaining before = 1#64 ↔ n + 1 = k := by
      rw [count]
      constructor
      · intro eq
        have h := congrArg BitVec.toNat eq
        simp [Nat.mod_eq_of_lt (show k - n < 2 ^ 64 by omega)] at h
        omega
      · intro eq
        rw [show k - n = 1 by omega]
    change (cycle before).pc = _
    rw [cp, beforePC, if_congr last rfl rfl]
    simp

theorem multiply_product (s : Arm64.State) (constant : hasReduction s)
    (count : remaining s = 128#64) (sumZero : (limbsState s).sum = ⟨0, 0⟩) :
    (limbsState (runMultiply s 128)).sum.pack =
      mul (limbsState s).input.pack (limbsState s).factor.pack := by
  have progress := (multiply_effect s constant 128 128 (by decide) (by decide) count).2.1
  rw [progress, show limbsState s = ⟨(limbsState s).input, ⟨0, 0⟩, (limbsState s).factor⟩ by
    rw [← sumZero]]
  rw [mulSteps_start]
  exact full_product _ _

#print axioms multiply_product
end AES128GHASH.ARM64
