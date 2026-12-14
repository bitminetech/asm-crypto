import Proofs.BlsG1AddAffine.RISCVStageTrace
import Proofs.BlsG1AddAffine.RISCVDecisions
import Proofs.BlsG1AddAffine.RISCVEmitPaths
import Proofs.BlsG1AddAffine.RISCVEmitGeneric
import Proofs.BlsG1Add.RISCVPublic

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1AddAffine.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access reg_zero)
open Crypto.Poly1305.RISCV64 (Op execute PublicFlow)
open Crypto.AES128CTR.RISCV64 (observations run_core)
open Crypto.BlsG1Add.RISCV64.Public (public_fragment publicPath)
open Crypto.BlsG1Add.Standard.RISCV64 (scanCode scanLoop)
open Crypto.BlsFp12Conjugate.RISCV64 (copyLoop runCopy loopObservations)

private theorem wrap_public {s t : CPU} {ops : List Op} {known selected : List Reg}
    (checked : (publicPath (aesOps ops) known).any (fun after => selected.all after.contains) = true)
    (same : PublicFlow known s t) :
    observations (aesOps ops) s = observations (aesOps ops) t ∧
      PublicFlow selected (execute ops s) (execute ops t) := by
  obtain ⟨trace,agree⟩ := public_fragment checked same
  have left : Crypto.AES128CTR.RISCV64.runDecoded (aesOps ops) s = execute ops s := run_core _ _
  have right : Crypto.AES128CTR.RISCV64.runDecoded (aesOps ops) t = execute ops t := run_core _ _
  rw [left,right] at agree
  exact ⟨trace,agree⟩

private theorem loop_copy_public {s t : CPU} (same : PublicFlow [0,7,29,30] s t) (n : Nat) :
    loopObservations s n = loopObservations t n ∧ PublicFlow [0,7,29,30] (runCopy s n) (runCopy t n) := by
  induction n with
  | zero => exact ⟨rfl,same⟩
  | succ n ih =>
    have safe : (publicPath copyLoop [0,7,29,30]).any
        (fun after => ([0,7,29,30] : List Reg).all after.contains) = true := by decide +kernel
    obtain ⟨trace,agreement⟩ := public_fragment safe ih.2
    exact ⟨congrArg₂ List.append ih.1 trace,agreement⟩

private theorem loop_zero_public {s t : CPU} (same : PublicFlow [0,7,30] s t) (n : Nat) :
    zeroObservations s n = zeroObservations t n ∧ PublicFlow [0,7,30] (zeroLoop s n) (zeroLoop t n) := by
  induction n with
  | zero => exact ⟨rfl,same⟩
  | succ n ih =>
    have safe : (publicPath (aesOps zeroCycle) [0,7,30]).any
        (fun after => ([0,7,30] : List Reg).all after.contains) = true := by decide +kernel
    obtain ⟨trace,agreement⟩ := wrap_public safe ih.2
    exact ⟨congrArg₂ List.append ih.1 trace,agreement⟩

private def scanRegisters (compares : Bool) : List Reg := if compares then [0,7,29,30] else [0,7,29]

private theorem loop_scan_public (compares : Bool) {s t : CPU} (same : PublicFlow (scanRegisters compares) s t) (n : Nat) :
    scanTrace compares s n = scanTrace compares t n ∧
      PublicFlow (scanRegisters compares) (scanLoop compares s n) (scanLoop compares t n) := by
  induction n with
  | zero => exact ⟨rfl,same⟩
  | succ n ih =>
    have safe : (publicPath (aesOps (scanCode compares)) (scanRegisters compares)).any
        (fun after => (scanRegisters compares).all after.contains) = true := by cases compares <;> decide +kernel
    obtain ⟨trace,agreement⟩ := wrap_public safe ih.2
    exact ⟨congrArg₂ List.append ih.1 trace,agreement⟩

theorem test_public (test : Test) {s t : CPU} (pc : s.pc = t.pc)
    (first : s.reg 18#5 = t.reg 18#5) (stack : s.reg 2#5 = t.reg 2#5) :
    test.trace s = test.trace t := by
  have initial : PublicFlow [0,2,18] s t := by
    refine ⟨pc,?_⟩
    intro r member
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
    rcases member with rfl | rfl | rfl
    · rw [reg_zero,reg_zero]
    · exact stack
    · exact first
  have checks : (publicPath (aesOps test.setup) [0,2,18]).any
      (fun after => (scanRegisters test.compares).all after.contains) = true := by cases test <;> decide +kernel
  obtain ⟨setup,known⟩ := wrap_public checks initial
  obtain ⟨events,atBranch⟩ := loop_scan_public test.compares known 6
  have branch (u : CPU) : observations (aesOps [test.branch]) u = [[.fetch u.pc 4]] := by
    cases test <;> rfl
  have final := congrArg (fun p => [[Access.fetch p 4]]) atBranch.pc
  exact congrArg₂ List.append (congrArg₂ List.append setup events)
    ((branch _).trans (final.trans (branch _).symm))

theorem copy_public (site : CopySite) {s t : CPU} (pc : s.pc = t.pc)
    (dest : s.reg 9#5 = t.reg 9#5)
    (source : site = .affineXY → s.reg 19#5 = t.reg 19#5) :
    copyTrace site s = copyTrace site t := by
  cases site <;> simp only [copyTrace]
  case affineXY =>
    have haveRegs : PublicFlow [0,9,19] s t := by
      refine ⟨pc,?_⟩
      intro r member
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
      rcases member with rfl | rfl | rfl
      · rw [reg_zero,reg_zero]
      · exact dest
      · exact source rfl
    obtain ⟨setup,flow⟩ := wrap_public (known := [0,9,19]) (selected := [0,7,29,30])
      (ops := CopySite.affineXY.setup) (by decide +kernel) haveRegs
    exact congrArg₂ List.append setup (loop_copy_public flow 12).1
  all_goals
    have haveRegs : PublicFlow [0,9] s t := by
      refine ⟨pc,?_⟩
      intro r member
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
      rcases member with rfl | rfl
      · rw [reg_zero,reg_zero]
      · exact dest
    first
      | obtain ⟨setup,flow⟩ := wrap_public (selected := [0,7,29,30])
          (ops := CopySite.affineZ.setup) (by decide +kernel) haveRegs
        exact congrArg₂ List.append setup (loop_copy_public flow 6).1
      | obtain ⟨setup,flow⟩ := wrap_public (selected := [0,7,29,30])
          (ops := CopySite.inverseX.setup) (by decide +kernel) haveRegs
        exact congrArg₂ List.append setup (loop_copy_public flow 6).1
      | obtain ⟨setup,flow⟩ := wrap_public (selected := [0,7,29,30])
          (ops := CopySite.inverseY.setup) (by decide +kernel) haveRegs
        exact congrArg₂ List.append setup (loop_copy_public flow 6).1

theorem result_copy_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5)
    (dest : s.reg 9#5 = t.reg 9#5) : resultCopyTrace s = resultCopyTrace t := by
  have regs : PublicFlow [0,2,9] s t := by
    refine ⟨pc,?_⟩
    intro r member
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
    rcases member with rfl | rfl | rfl
    · rw [reg_zero,reg_zero]
    · exact sp
    · exact dest
  obtain ⟨setup,flow⟩ := wrap_public (selected := [0,7,29,30]) (ops := resultCopySetup) (by decide +kernel) regs
  exact congrArg₂ List.append setup (loop_copy_public flow 18).1

theorem zero_public {s t : CPU} (pc : s.pc = t.pc) (dest : s.reg 9#5 = t.reg 9#5) :
    zeroTrace s = zeroTrace t := by
  have regs : PublicFlow [0,9] s t := by
    refine ⟨pc,?_⟩
    intro r member
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
    rcases member with rfl | rfl
    · rw [reg_zero,reg_zero]
    · exact dest
  obtain ⟨setup,flow⟩ := wrap_public (selected := [0,7,30]) (ops := zeroSetup) (by decide +kernel) regs
  exact congrArg₂ List.append setup (loop_zero_public flow 6).1

end Crypto.BlsG1AddAffine.RISCV64
