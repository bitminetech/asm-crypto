import Proofs.BlsFp12CyclotomicPow.RISCVCopy

set_option autoImplicit false
set_option maxRecDepth 15000

namespace Crypto.BlsFp12CyclotomicPow.RISCV64

open Crypto.RISCV64 (CPU Addr Instruction Branch Width reg_zero)

def shiftWord : Op := .shiftRight 5 19 20
def maskBit : Op := scalar (.andi 5 5 1#64) 4
def skipProduct : Op := scalar (.branch .eq 5 0 14#64) 4
def decrement : Op := scalar (.addi 20 20 (-1#64)) 2
def seekBranch : Op := scalar (.branch .ne 5 0 8#64) 4
def seekJump : Op := scalar (.jump (-10#64)) 2
def topExit : Op := .branchNegative 20 40#64
def repeatRound : Op := .branchNonnegative 20 (-32#64)

theorem control_sites :
    fragment 0x9a [shiftWord, seekBranch, decrement, seekJump] = true ∧
    fragment 0xa6 [decrement, topExit] = true ∧
    fragment 0xb4 [shiftWord, maskBit, skipProduct] = true ∧
    fragment 0xca [decrement, repeatRound] = true := by decide +kernel

theorem shift_effect (s : CPU) (i : Fin 64) (counter : s.reg 20#5 = BitVec.ofNat 64 i.val) :
    shiftWord.step s = (s.advance 4).put 5 (s.reg 19 >>> i.val) := by
  have bits : ((s.reg 20#5).setWidth 6).toNat = i.val := by
    rw [counter, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have inside := i.isLt
    rw [Nat.mod_eq_of_lt (by omega : i.val < 2^64), Nat.mod_eq_of_lt i.isLt]
  change (s.advance 4).put 5 (s.reg 19 >>> ((s.reg 20#5).setWidth 6).toNat) = _
  rw [bits]

private theorem mask_zero (w : Addr) : w &&& 1#64 = 0#64 ↔ w.getLsbD 0 = false := by
  rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD]
  cases w.getLsbD 0 <;> decide +kernel

theorem bit_test (s : CPU) (i : Fin 64) (counter : s.reg 20#5 = BitVec.ofNat 64 i.val) :
    let out := execute [shiftWord, maskBit, skipProduct] s
    out.pc = (if (s.reg 19).getLsbD i.val then s.pc + 12#64 else s.pc + 22#64) ∧
      out.reg 20 = s.reg 20 ∧ out.reg 19 = s.reg 19 ∧ out.mem = s.mem := by
  let t := (s.advance 4).put 5 (s.reg 19 >>> i.val)
  let u := (t.advance 4).put 5 ((s.reg 19 >>> i.val) &&& 1#64)
  have t_eq : shiftWord.step s = t := shift_effect s i counter
  have u_eq : maskBit.step t = u := by
    unfold maskBit
    rw [scalar_step]
    simp (config := {decide := true}) [Instruction.step, t, u, CPU.reg, CPU.put]
  have effect : execute [shiftWord, maskBit, skipProduct] s = skipProduct.step u := by
    change skipProduct.step (maskBit.step (shiftWord.step s)) = _
    rw [t_eq, u_eq]
  rw [effect]
  have reg : u.reg 5#5 = (s.reg 19 >>> i.val) &&& 1#64 := by
    simp (config := {decide := true}) [u, CPU.put, CPU.reg]
  have zero : u.reg 5#5 = u.reg 0#5 ↔ (s.reg 19).getLsbD i.val = false := by
    rw [show u.reg 0#5 = 0#64 from reg_zero u, reg, mask_zero, BitVec.getLsbD_ushiftRight, Nat.add_zero]
  have pc : u.pc = s.pc + 8#64 := by change s.pc + 4#64 + 4#64 = _; bv_omega
  have mode : skipProduct.step u =
      if (s.reg 19).getLsbD i.val = false then {u with pc := u.pc + 14#64} else u.advance 4 := by
    simp only [skipProduct, scalar_step, Instruction.step, Branch.taken, beq_iff_eq]
    have zero' : u.reg 5 = u.reg 0 ↔ (s.reg 19).getLsbD i.val = false := zero
    simp only [zero']
  have mem : u.mem = s.mem := rfl
  have ctr : u.reg 20#5 = s.reg 20#5 := by simp [u, t, CPU.put, CPU.reg, CPU.advance]
  have exp : u.reg 19#5 = s.reg 19#5 := by simp [u, t, CPU.put, CPU.reg, CPU.advance]
  have offset : u.pc = s.pc + 8#64 := pc
  rw [mode]
  cases chosen : (s.reg 19).getLsbD i.val
  · simp only [chosen, if_pos rfl, Bool.false_eq_true, if_false]
    refine ⟨?_, ctr, exp, mem⟩
    change u.pc + 14#64 = _
    rw [offset]
    bv_omega
  · simp only [chosen, Bool.true_eq_false, if_false, if_true]
    refine ⟨?_, ctr, exp, mem⟩
    change u.pc + 4#64 = _
    rw [offset]
    bv_omega

private theorem small_signed :
    ∀ i : Fin 64, ((BitVec.ofNat 64 i.val + (-1#64)).toInt < 0) ↔ i.val = 0 := by
  decide +kernel

theorem top_latch (s : CPU) (i : Fin 64) (counter : s.reg 20#5 = BitVec.ofNat 64 i.val) :
    let out := execute [decrement, topExit] s
    out.pc = (if i.val = 0 then s.pc + 42#64 else s.pc + 6#64) ∧
      out.reg 20#5 = s.reg 20#5 + (-1#64) ∧ out.mem = s.mem := by
  dsimp only
  have middle : decrement.step s = (s.advance 2).put 20 (s.reg 20 + (-1#64)) := rfl
  have seq : execute [decrement, topExit] s = topExit.step (decrement.step s) := rfl
  rw [seq, middle]
  let t := (s.advance 2).put 20 (s.reg 20 + (-1#64))
  have hreg : t.reg 20#5 = s.reg 20#5 + (-1#64) := by simp [t, CPU.put, CPU.reg]
  have hpc : t.pc = s.pc + 2#64 := rfl
  let endState := if (t.reg 20#5).toInt < 0 then {t with pc := t.pc + 40#64} else t.advance 4
  change endState.pc = _ ∧ endState.reg 20#5 = _ ∧ endState.mem = _
  have sign : (t.reg 20#5).toInt < 0 ↔ i.val = 0 := by
    rw [hreg, counter]
    exact small_signed i
  have mem : t.mem = s.mem := rfl
  by_cases z : i.val = 0
  · rw [if_pos z]
    refine ⟨?_, ?_, ?_⟩ <;> simp only [endState, if_pos (sign.mpr z)]
    · change t.pc + 40#64 = _
      rw [hpc]
      bv_omega
    · change t.reg 20#5 = _
      exact hreg
    · exact mem
  · have positive : ¬(t.reg 20#5).toInt < 0 := fun h => z (sign.mp h)
    rw [if_neg z]
    refine ⟨?_, ?_, ?_⟩ <;> simp only [endState, if_neg positive]
    · change t.pc + 4#64 = _
      rw [hpc]
      bv_omega
    · change t.reg 20#5 = _
      exact hreg
    · exact mem

theorem round_latch (s : CPU) (i : Fin 64) (counter : s.reg 20#5 = BitVec.ofNat 64 i.val) :
    let out := execute [decrement, repeatRound] s
    out.pc = (if i.val = 0 then s.pc + 6#64 else s.pc - 30#64) ∧
      out.reg 20#5 = s.reg 20#5 + (-1#64) ∧ out.mem = s.mem := by
  dsimp only
  have middle : decrement.step s = (s.advance 2).put 20 (s.reg 20 + (-1#64)) := rfl
  have seq : execute [decrement, repeatRound] s = repeatRound.step (decrement.step s) := rfl
  rw [seq, middle]
  let t := (s.advance 2).put 20 (s.reg 20 + (-1#64))
  have hreg : t.reg 20#5 = s.reg 20#5 + (-1#64) := by simp [t, CPU.put, CPU.reg]
  have hpc : t.pc = s.pc + 2#64 := rfl
  have sign : (t.reg 20#5).toInt < 0 ↔ i.val = 0 := by
    rw [hreg, counter]
    exact small_signed i
  have mem : t.mem = s.mem := rfl
  by_cases z : i.val = 0
  · have stop : ¬0 ≤ (t.reg 20#5).toInt := Int.not_le.mpr (sign.mpr z)
    have next : repeatRound.step t = t.advance 4 := by
      change (if 0 ≤ (t.reg 20#5).toInt then {t with pc := t.pc + (-32#64)} else t.advance 4) = _
      exact if_neg stop
    change (repeatRound.step t).pc = _ ∧ (repeatRound.step t).reg 20#5 = _ ∧ (repeatRound.step t).mem = _
    rw [next, if_pos z]
    refine ⟨?_, hreg, mem⟩
    change t.pc + 4#64 = _
    rw [hpc]
    bv_omega
  · have again : 0 ≤ (t.reg 20#5).toInt := Int.le_of_not_gt (fun h => z (sign.mp h))
    have next : repeatRound.step t = {t with pc := t.pc + (-32#64)} := by
      change (if 0 ≤ (t.reg 20#5).toInt then {t with pc := t.pc + (-32#64)} else t.advance 4) = _
      exact if_pos again
    change (repeatRound.step t).pc = _ ∧ (repeatRound.step t).reg 20#5 = _ ∧ (repeatRound.step t).mem = _
    rw [next, if_neg z]
    let u := {t with pc := t.pc + (-32#64)}
    have ureg : u.reg 20#5 = t.reg 20#5 := by
      unfold CPU.reg
      rw [show u.regs = t.regs from rfl]
    have umem : u.mem = t.mem := rfl
    have tail : u.reg 20#5 = s.reg 20#5 + (-1#64) ∧ u.mem = s.mem :=
      ⟨ureg.trans hreg, umem.trans mem⟩
    refine ⟨?_, tail⟩
    change t.pc + (-32#64) = _
    rw [hpc]
    bv_omega

end Crypto.BlsFp12CyclotomicPow.RISCV64
