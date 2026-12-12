import Proofs.BlsFp2MulNrStandard.RISCVResources

namespace Crypto.BlsFp2MulNrStandard.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Reg Addr Access reg_put)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations observations_append runDecoded run_append linear_run_pc)
open Crypto.P256.ModAdd.RISCV64 (SizedWindows sizedPhaseChecked sized_phase_grants)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)
open Crypto.Poly1305.RISCV64 (scalar)
open Crypto.BlsFpSub.RISCV64.Standard (fullCode)

set_option maxRecDepth 10000

def allocate : List Op := enter.take 1
def save : List Op := enter.drop 1
def prepareUpper : List Op := args.map .core
def restore : List Op := leave.take 4
def ret : List Op := leave.drop 4

theorem enter_parts : enter = allocate ++ save := by decide +kernel
theorem leave_parts : leave = restore ++ ret := by decide +kernel

theorem path_checks :
    checkFragment Image.riscvInstructions 0 allocate = true ∧
    checkFragment Image.riscvInstructions 2 save = true ∧
    checkFragment Image.riscvInstructions 22 [branch false 22] = true ∧
    checkFragment Image.riscvInstructions 26 prepareUpper = true ∧
    checkFragment Image.riscvInstructions 34 [branch true 34] = true ∧
    checkFragment Image.riscvInstructions 38 restore = true ∧
    checkFragment Image.riscvInstructions 46 ret = true := by
  decide +kernel

theorem effect_checks :
    sizedPhaseChecked 32 [] [] allocate = true ∧
    sizedPhaseChecked 32 [] [2] save = true ∧
    sizedPhaseChecked 32 [] [] prepareUpper = true ∧
    sizedPhaseChecked 32 [] [] [branch false 22] = true ∧
    sizedPhaseChecked 32 [] [] [branch true 34] = true ∧
    sizedPhaseChecked 32 [2] [] restore = true ∧
    sizedPhaseChecked 32 [] [] ret = true := by
  decide +kernel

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
    rw [(allocated s).2]
    exact (first.keeps_permissions g).stackWrite off aligned fits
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
    rw [sp]
    exact g.stackRead off aligned fits
  have first := Path.one p .caller path_checks.2.2.2.2.2.1 pc (sized_phase_grants w effect_checks.2.2.2.2.2.1)
  have retPC : (runDecoded restore t).pc = s.pc + BitVec.ofNat 64 46 := by
    rw [linear_run_pc restore t (by decide +kernel), pc, resume, BitVec.add_assoc]
    rfl
  have second := Path.one (first.keeps_placed p) .caller path_checks.2.2.2.2.2.2 retPC
    (no_windows effect_checks.2.2.2.2.2.2)
  rw [← leave_effect, leave_parts, run_append, observations_append]
  exact first.append second

theorem branch_path {s t : CPU} (hi : Bool) (p : Placed s t)
    (pc : t.pc = s.pc + BitVec.ofNat 64 (callOffset hi)) :
    Path s t (observations [branch hi (callOffset hi)] t) (invoked s.pc hi t) := by
  have verified : checkFragment Image.riscvInstructions (callOffset hi) [branch hi (callOffset hi)] = true := by
    cases hi <;> decide +kernel
  have quiet : sizedPhaseChecked 32 [] [] [branch hi (callOffset hi)] = true := by cases hi <;> decide +kernel
  have run := Path.one p .caller verified pc (no_windows quiet)
  change Path s t _ ((branch hi (callOffset hi)).step t) at run
  rwa [branch_effect _ _ _ pc] at run

theorem sub_path {s t : CPU} (p : Placed s t) (g : Permissions s t)
    (pc : t.pc = childBase s.pc false)
    (a : t.reg 10#5 = (lane (left s) false).base)
    (b : t.reg 11#5 = (lane (right s) true).base)
    (out : t.reg 12#5 = (lane (destination s) false).base) :
    Path s t (observations fullCode t) (runDecoded fullCode t) := by
  have shift (r : Region) (hi : Bool) (off : Nat) : (lane r hi).base + BitVec.ofNat 64 off =
      r.base + BitVec.ofNat 64 (offset hi + off) := by
    simp only [lane, Crypto.HMACSHA256.regionSlice, BitVec.ofNat_add, BitVec.add_assoc]
  have aligned (hi : Bool) (off : Nat) (even : off % 8 = 0) : (offset hi + off) % 8 = 0 := by
    cases hi <;> simp [offset, Nat.add_mod, even]
  have bounded (hi : Bool) (off : Nat) (small : off + 8 ≤ 48) : offset hi + off + 8 ≤ 96 := by
    have := lane_fits hi
    omega
  refine Path.one p .fpSub Crypto.BlsFpSub.RISCV64.Standard.checked_image (by simpa [ImageId.addr] using pc)
    (Crypto.BlsFpSub.RISCV64.Standard.entry_grants ⟨?_, ?_, ?_, ?_⟩)
  · intro off h fit
    rw [a, shift]
    exact g.left _ (aligned false _ h) (bounded false _ fit)
  · intro off h fit
    rw [b, shift]
    exact g.right _ (aligned true _ h) (bounded true _ fit)
  · intro off h fit
    rw [pc]
    exact g.table false _ h fit
  · intro off h fit
    rw [out, shift]
    exact g.result _ (aligned false _ h) (bounded false _ fit)

theorem add_path {s t : CPU} (p : Placed s t) (g : Permissions s t)
    (pc : t.pc = childBase s.pc true)
    (a : t.reg 10#5 = (lane (left s) false).base)
    (b : t.reg 11#5 = (lane (right s) true).base)
    (out : t.reg 12#5 = (lane (destination s) true).base) :
    Path s t (observations Crypto.BlsFpAdd.RISCV64.Standard.fullCode t) (runDecoded Crypto.BlsFpAdd.RISCV64.Standard.fullCode t) := by
  have shift (r : Region) (hi : Bool) (off : Nat) : (lane r hi).base + BitVec.ofNat 64 off =
      r.base + BitVec.ofNat 64 (offset hi + off) := by
    simp only [lane, Crypto.HMACSHA256.regionSlice, BitVec.ofNat_add, BitVec.add_assoc]
  have aligned (hi : Bool) (off : Nat) (even : off % 8 = 0) : (offset hi + off) % 8 = 0 := by
    cases hi <;> simp [offset, Nat.add_mod, even]
  have bounded (hi : Bool) (off : Nat) (small : off + 8 ≤ 48) : offset hi + off + 8 ≤ 96 := by
    have := lane_fits hi
    omega
  refine Path.one p .fpAdd Crypto.BlsFpAdd.RISCV64.Standard.checked_image (by simpa [ImageId.addr] using pc)
    (Crypto.BlsFpAdd.RISCV64.Standard.entry_grants ⟨?_, ?_, ?_, ?_⟩)
  · intro off h fit
    rw [a, shift]
    exact g.left _ (aligned false _ h) (bounded false _ fit)
  · intro off h fit
    rw [b, shift]
    exact g.right _ (aligned true _ h) (bounded true _ fit)
  · intro off h fit
    rw [pc]
    exact g.table true _ h fit
  · intro off h fit
    rw [out, shift]
    exact g.result _ (aligned true _ h) (bounded true _ fit)

end Crypto.BlsFp2MulNrStandard.RISCV64
