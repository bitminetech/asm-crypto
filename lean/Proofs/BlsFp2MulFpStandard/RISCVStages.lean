import Proofs.BlsFp2MulFpStandard.RISCVResources

namespace Crypto.BlsFp2MulFpStandard.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Reg Addr Access reg_put)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations observations_append runDecoded run_append linear_run_pc)
open Crypto.P256.ModAdd.RISCV64 (SizedWindows sizedPhaseChecked sized_phase_grants)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)
open Crypto.BlsFp2Add.RISCV64 (args)
open Crypto.Poly1305.RISCV64 (scalar)
open Crypto.BlsFpMul.RISCV64.StandardCall (stagedCode CallGrants call_grants poolAddress)
open Crypto.Kzg.FrMul.RISCV64 (savedStack)

set_option maxRecDepth 10000

def allocate : List Op := enter.take 1
def save : List Op := enter.drop 1
def prepareUpper : List Op := upperArgs
def restore : List Op := leave.take 4
def ret : List Op := leave.drop 4

theorem enter_parts : enter = allocate ++ save := by decide +kernel
theorem leave_parts : leave = restore ++ ret := by decide +kernel

theorem path_checks :
    checkFragment Image.riscvInstructions 0 allocate = true ∧
    checkFragment Image.riscvInstructions 2 save = true ∧
    checkFragment Image.riscvInstructions 16 [branch 16] = true ∧
    checkFragment Image.riscvInstructions 20 prepareUpper = true ∧
    checkFragment Image.riscvInstructions 30 [branch 30] = true ∧
    checkFragment Image.riscvInstructions 34 restore = true ∧
    checkFragment Image.riscvInstructions 42 ret = true := by
  decide +kernel

theorem effect_checks :
    sizedPhaseChecked 32 [] [] allocate = true ∧
    sizedPhaseChecked 32 [] [2] save = true ∧
    sizedPhaseChecked 32 [] [] prepareUpper = true ∧
    sizedPhaseChecked 32 [] [] [branch 16] = true ∧
    sizedPhaseChecked 32 [] [] [branch 30] = true ∧
    sizedPhaseChecked 32 [2] [] restore = true ∧
    sizedPhaseChecked 32 [] [] ret = true := by
  decide +kernel

theorem ownStack (s : CPU) (off : Nat) : (stack s).base + BitVec.ofNat 64 off =
    (totalStack s).base + BitVec.ofNat 64 (80 + off) := by
  simp only [stack, frameBase, totalStack, BitVec.ofNat_add, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  congr 1
  rw [← BitVec.add_assoc]
  rfl

theorem no_windows {s : CPU} {ops : List Op}
    (checked : sizedPhaseChecked 32 [] [] ops = true) : DataGrants ops s :=
  sized_phase_grants ⟨by simp, by simp⟩ checked

theorem allocated (s : CPU) :
    (runDecoded allocate s).pc = s.pc + 2#64 ∧ (runDecoded allocate s).reg 2#5 = (stack s).base := by
  simp (config := {decide := true}) [allocate, enter, runDecoded,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    reg_put, stack, frameBase, BitVec.sub_eq_add_neg]

theorem entry_path (s : CPU) (p : Placed s s) (g : Permissions s s) :
    Path s s (observations enter s) (entered s) := by
  have pc : s.pc = ImageId.addr s .caller + BitVec.ofNat 64 0 := by simp [ImageId.addr]
  have first := Path.one p .caller path_checks.1 pc (no_windows effect_checks.1)
  have w : SizedWindows 32 [] [2] (runDecoded allocate s) := by
    refine ⟨by simp, ?_⟩
    intro r member off aligned fits
    have eq : r = 2#5 := by simpa using member
    subst r
    rw [(allocated s).2, ownStack]
    exact (first.keeps_permissions g).stackWrite _ (by omega) (by change _ ≤ 112; omega)
  have second := Path.one (first.keeps_placed p) .caller path_checks.2.1 (allocated s).1
    (sized_phase_grants w effect_checks.2.1)
  rw [← enter_effect, enter_parts, run_append, observations_append]
  exact first.append second

theorem exit_path {s t : CPU} (p : Placed s t) (g : Permissions s t)
    (pc : t.pc = resume s.pc true) (sp : t.reg 2#5 = (stack s).base) :
    Path s t (observations leave t) (returned t) := by
  have w : SizedWindows 32 [2] [] t := by
    refine ⟨?_, by simp⟩
    intro r member off aligned fits
    have eq : r = 2#5 := by simpa using member
    subst r
    rw [sp, ownStack]
    exact g.stackRead _ (by omega) (by change _ ≤ 112; omega)
  have first := Path.one p .caller path_checks.2.2.2.2.2.1 pc (sized_phase_grants w effect_checks.2.2.2.2.2.1)
  have retPC : (runDecoded restore t).pc = s.pc + BitVec.ofNat 64 42 := by
    rw [linear_run_pc restore t (by decide +kernel), pc, resume, BitVec.add_assoc]
    rfl
  have second := Path.one (first.keeps_placed p) .caller path_checks.2.2.2.2.2.2 retPC
    (no_windows effect_checks.2.2.2.2.2.2)
  rw [← leave_effect, leave_parts, run_append, observations_append]
  exact first.append second

theorem branch_path {s t : CPU} (hi : Bool) (p : Placed s t)
    (pc : t.pc = s.pc + BitVec.ofNat 64 (callOffset hi)) :
    Path s t (observations [branch (callOffset hi)] t) (invoked s.pc hi t) := by
  have verified : checkFragment Image.riscvInstructions (callOffset hi) [branch (callOffset hi)] = true := by
    cases hi <;> decide +kernel
  have quiet : sizedPhaseChecked 32 [] [] [branch (callOffset hi)] = true := by cases hi <;> decide +kernel
  have run := Path.one p .caller verified pc (no_windows quiet)
  change Path s t _ ((branch (callOffset hi)).step t) at run
  rwa [branch_effect _ _ _ pc] at run

theorem child_path {s t : CPU} (p : Placed s t) (g : Permissions s t) (hi : Bool)
    (pc : t.pc = childBase s.pc)
    (a : t.reg 10#5 = (lane (left s) hi).base)
    (b : t.reg 11#5 = (right s).base)
    (sp : t.reg 2#5 = (stack s).base)
    (out : t.reg 12#5 = (lane (destination s) hi).base) :
    Path s t (observations (stagedCode.map .core) t) (runDecoded (stagedCode.map .core) t) := by
  have shift (r : Region) (off : Nat) : (lane r hi).base + BitVec.ofNat 64 off =
      r.base + BitVec.ofNat 64 (offset hi + off) := by
    simp only [lane, Crypto.HMACSHA256.regionSlice, BitVec.ofNat_add, BitVec.add_assoc]
  have aligned (off : Nat) (even : off % 8 = 0) : (offset hi + off) % 8 = 0 := by
    cases hi <;> simp [offset, Nat.add_mod, even]
  have bounded (off : Nat) (small : off + 8 ≤ 48) : offset hi + off + 8 ≤ 96 := by
    have := lane_fits hi
    omega
  have grants : CallGrants t := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro off h fit
      rw [show t.reg 10 = _ from a, shift]
      exact g.left _ (aligned _ h) (bounded _ fit)
    · intro off h fit
      rw [show t.reg 11 = _ from b]
      exact g.right _ h fit
    · intro off h fit
      have eq : poolAddress t = (constants s).base := by simp [poolAddress, constants, pc]
      rw [eq]
      exact g.table _ h fit
    · intro off h fit
      rw [show t.reg 12 = _ from out, shift]
      exact g.result _ (aligned _ h) (bounded _ fit)
    · intro off h fit
      have eq : savedStack t = (totalStack s).base := by
        simp [savedStack, totalStack, sp, stack, frameBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rw [eq]
      exact g.stackRead _ h (by change _ ≤ 112; omega)
    · intro off h fit
      have eq : savedStack t = (totalStack s).base := by
        simp [savedStack, totalStack, sp, stack, frameBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rw [eq]
      exact g.stackWrite _ h (by change _ ≤ 112; omega)
  have checked : checkFragment ImageId.fpMul.bytes 0 (stagedCode.map Op.core) = true := by
    decide +kernel
  apply Path.one p .fpMul checked (by simpa [ImageId.addr] using pc)
  have raw := call_grants t grants
  clear grants checked p g
  have lift (ops : List Crypto.Poly1305.RISCV64.Op) (s : CPU)
      (h : Crypto.Poly1305.RISCV64.DataGrants ops s) : DataGrants (ops.map Op.core) s := by
    induction ops generalizing s with
    | nil => exact trivial
    | cons op tail ih => exact ⟨h.1, ih _ h.2⟩
  exact lift _ _ raw

end Crypto.BlsFp2MulFpStandard.RISCV64
