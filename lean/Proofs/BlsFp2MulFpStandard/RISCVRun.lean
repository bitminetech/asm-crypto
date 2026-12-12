import Proofs.BlsFp2MulFpStandard.RISCVLeaf

namespace Crypto.BlsFp2MulFpStandard.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access reg_put)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations observations_append observations_length runDecoded run_append)
open Crypto.P256.ModAdd.RISCV64 (sized_phase_public)

set_option maxRecDepth 10000

theorem bridge_facts (t : CPU) :
    (runDecoded prepareUpper t).mem = t.mem ∧ (runDecoded prepareUpper t).pc = t.pc + 10#64 ∧
      (runDecoded prepareUpper t).reg 2#5 = t.reg 2#5 ∧
      (runDecoded prepareUpper t).reg 10#5 = t.reg 9#5 + 48#64 ∧
      (runDecoded prepareUpper t).reg 11#5 = t.reg 18#5 ∧
      (runDecoded prepareUpper t).reg 12#5 = t.reg 19#5 + 48#64 :=
  by
    simp (config := {decide := true}) [prepareUpper, upperArgs, runDecoded, Op.step,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.reg,
      Crypto.RISCV64.CPU.put, BitVec.add_assoc]

theorem bridge_keeps (t : CPU) (r : Reg) (away : r ≠ 10#5 ∧ r ≠ 11#5 ∧ r ≠ 12#5) :
    (runDecoded prepareUpper t).reg r = t.reg r := by
  apply Crypto.AES128CTR.RISCV64.run_keeps_register
  have checked : prepareUpper.all (fun op => op.registerTarget.all
      (fun q => [10#5, 11#5, 12#5].contains q)) = true := by decide +kernel
  intro op member hit
  have included := List.all_eq_true.mp checked op member
  rw [hit, Option.all_some] at included
  simp [away.1, away.2.1, away.2.2] at included

theorem middle_keeps (s : CPU) (r : Reg) (away : r ≠ 10#5 ∧ r ≠ 11#5 ∧ r ≠ 12#5) :
    (middle s).reg r = (lowDone s).reg r := bridge_keeps _ r away

theorem middle_pc {s : CPU} (r : ScalarResult s false (lowEntry s) (lowDone s)) :
    (middle s).pc = s.pc + BitVec.ofNat 64 (callOffset true) := by
  change (runDecoded prepareUpper (lowDone s)).pc = _
  rw [(bridge_facts (lowDone s)).2.1, r.pc, resume, BitVec.add_assoc]
  rfl

theorem launched_mem (base : Addr) (v : CPU) : (invoked base true v).mem = v.mem := by
  unfold invoked
  exact Crypto.RISCV64.memory_put v 1#5 (resume base true)
private theorem launched_pc (base : Addr) (v : CPU) : (invoked base true v).pc = childBase base := rfl
private theorem upper_base (r : Region) : r.base + 48#64 = (lane r true).base := rfl

private theorem physical_upper {s v : CPU}
    (sp : v.reg 2#5 = (stack s).base)
    (a : v.reg 10#5 = (left s).base + 48#64)
    (b : v.reg 11#5 = (right s).base)
    (out : v.reg 12#5 = (destination s).base + 48#64)
    (savedA : v.reg 9#5 = (left s).base)
    (savedB : v.reg 18#5 = (right s).base)
    (savedOut : v.reg 19#5 = (destination s).base)
    (memory : ∀ p, ¬(totalStack s).Contains p → ¬(destination s).Contains p → v.mem.cells p = s.mem.cells p) :
    Ready s true (invoked s.pc true v) := by
  refine ⟨launched_pc _ _, branch_link _ _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (branch_preserves_reg _ _ _ _ (by decide)).trans sp
  · exact (branch_preserves_reg _ _ _ _ (by decide)).trans (a.trans (upper_base _))
  · exact (branch_preserves_reg _ _ _ _ (by decide)).trans b
  · exact (branch_preserves_reg _ _ _ _ (by decide)).trans (out.trans (upper_base _))
  · exact (branch_preserves_reg _ _ _ _ (by decide)).trans savedA
  · exact (branch_preserves_reg _ _ _ _ (by decide)).trans savedB
  · exact (branch_preserves_reg _ _ _ _ (by decide)).trans savedOut
  · intro p hspace hresult
    rw [launched_mem]
    exact memory p hspace hresult

theorem ready_after_bridge {s first t : CPU} (lo : ScalarResult s false first t) :
    Ready s true (invoked s.pc true (runDecoded prepareUpper t)) := by
  have mid := bridge_facts t
  exact physical_upper (mid.2.2.1.trans lo.sp)
    (mid.2.2.2.1.trans (congrArg (· + 48#64) lo.savedA))
    (mid.2.2.2.2.1.trans lo.savedB)
    (mid.2.2.2.2.2.trans (congrArg (· + 48#64) lo.savedOut))
    ((bridge_keeps t 9#5 (by decide)).trans lo.savedA)
    ((bridge_keeps t 18#5 (by decide)).trans lo.savedB)
    ((bridge_keeps t 19#5 (by decide)).trans lo.savedOut)
    (fun p hs hr => congrArg (fun m => m.cells p) mid.1 |>.trans (lo.before p hs hr))

theorem higher_ready {s : CPU} (lo : ScalarResult s false (lowEntry s) (lowDone s)) : Ready s true (highEntry s) :=
  ready_after_bridge lo

def trace (s : CPU) : List (List Access) :=
  observations enter s ++ observations [branch 16] (entered s) ++ observations fullCode (lowEntry s) ++
    observations prepareUpper (lowDone s) ++ observations [branch 30] (middle s) ++
    observations fullCode (highEntry s) ++ observations leave (highDone s)

def stepCount : Nat := enter.length + 1 + fullCode.length + prepareUpper.length + 1 + fullCode.length + leave.length

theorem trace_size (s : CPU) : (trace s).length = stepCount := by
  simp only [trace, stepCount, List.length_append, observations_length, List.length_cons, List.length_nil]

theorem native_path {base : Addr} (c : Resources base) : Path c.cpu c.cpu (trace c.cpu) (native c.cpu) := by
  let s := c.cpu
  have g := initialPermissions c
  have entry := entry_path s c.placed g
  have branch0 := branch_path false (entry.keeps_placed c.placed) (entry_pc s)
  have through0 := entry.append branch0
  have lo := lower_ready c
  have first := child_path (through0.keeps_placed c.placed) (through0.keeps_permissions g) false
    lo.pc lo.a lo.b lo.sp lo.out
  have throughLow := through0.append first
  have low := scalar_result c lo
  have setup := Path.one (throughLow.keeps_placed c.placed) .caller path_checks.2.2.2.1 low.pc
    (no_windows effect_checks.2.2.1)
  have throughSetup := throughLow.append setup
  have branch1 := branch_path true (throughSetup.keeps_placed c.placed) (middle_pc low)
  have through1 := throughSetup.append branch1
  have hi := higher_ready low
  have second := child_path (through1.keeps_placed c.placed) (through1.keeps_permissions g) true
    hi.pc hi.a hi.b hi.sp hi.out
  have throughHigh := through1.append second
  have high := scalar_result c hi
  have tail := exit_path (throughHigh.keeps_placed c.placed) (throughHigh.keeps_permissions g) high.pc high.sp
  simpa only [trace, List.append_assoc] using throughHigh.append tail

end Crypto.BlsFp2MulFpStandard.RISCV64
