import Proofs.BlsG1Mul.RISCVStandardResourcesPreserved
import Proofs.BlsG1Mul.RISCVStandardChildPublic

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsG1Double (readPoint pointValue)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem double_workspace_child (entry s : CPU) (rights : WorkspaceRights s)
    (sp : (s.reg 2#5).toNat % 16 = 0) (ra : (s.reg 1#5).toNat % 2 = 0)
    (input : s.reg 10#5 = s.reg 2#5)
    (output : s.reg 11#5 = s.reg 2#5 + 288#64)
    (code : DoubleCode s)
    (canonical : ∀ i, Crypto.BlsG1Double.inputValue
      (Crypto.BlsG1Double.Standard.RISCV64.layout s) s.mem i < modulus)
    (pc : s.pc = doubleBase entry.pc) :
    let r := double_workspace_resources s rights sp ra input output code canonical
    let c := Crypto.BlsG1Double.Standard.RISCV64.clipped r
    let sc := Crypto.BlsG1Double.Standard.RISCV64.scopeAt s
    ∃ out events, Crypto.RISCV64.Linked.Replay (imagesAt entry) s events out ∧
      Crypto.BlsG1Double.Standard.RISCV64.Transcript c (Crypto.BlsFp6Mul.RISCV64.view sc out) events ∧
      pointValue out.mem (s.reg 2#5 + 288#64) =
        Crypto.BlsG1Double.reference (readPoint s.mem (s.reg 2#5)) ∧
      Crypto.BlsG1Double.Standard.RISCV64.ReturnFacts s out ∧ out.reg 10#5 = 0#64 ∧
      (∀ p, ¬sc.exclusive p → out.mem.cells p = s.mem.cells p) := by
  dsimp only
  let r := double_workspace_resources s rights sp ra input output code canonical
  let c := Crypto.BlsG1Double.Standard.RISCV64.clipped r
  let sc := Crypto.BlsG1Double.Standard.RISCV64.scopeAt s
  have seen : c.cpu = Crypto.BlsFp6Mul.RISCV64.view sc s := rfl
  have placement : c.cpu.pc = doubleBase entry.pc := pc
  obtain ⟨out,events,path,trace,result,frame⟩ := double_child_transcript entry s c sc seen placement
  have val := double_value_restored s out (Crypto.BlsFp6Mul.RISCV64.view sc out) c sc seen rfl result
  have caller := result.caller
  have status := result.status
  rw [seen] at caller
  have actualCaller : Crypto.BlsG1Double.Standard.RISCV64.ReturnFacts s out :=
    ⟨by simpa only [Crypto.BlsFp6Mul.RISCV64.view_pc, Crypto.BlsFp6Mul.RISCV64.view_register] using caller.pc,
     by simpa only [Crypto.BlsFp6Mul.RISCV64.view_register] using caller.sp,
     fun i => by simpa only [Crypto.BlsFp6Mul.RISCV64.view_register] using caller.saved i⟩
  have actualStatus : out.reg 10#5 = 0#64 := by
    simpa only [Crypto.BlsFp6Mul.RISCV64.view_register] using status
  have actualValue : pointValue out.mem (s.reg 2#5 + 288#64) =
      Crypto.BlsG1Double.reference (readPoint s.mem (s.reg 2#5)) := by
    change pointValue out.mem (s.reg 11#5) = Crypto.BlsG1Double.reference (readPoint s.mem (s.reg 10#5)) at val
    rw [input, output] at val
    exact val
  exact ⟨out,events,path,trace,actualValue,actualCaller,actualStatus,frame⟩

theorem add_workspace_child (entry s : CPU) (rights : WorkspaceRights s)
    (sp : (s.reg 2#5).toNat % 16 = 0) (ra : (s.reg 1#5).toNat % 2 = 0)
    (first : s.reg 10#5 = s.reg 2#5 + 288#64)
    (second : s.reg 11#5 = s.reg 2#5 + 144#64)
    (output : s.reg 12#5 = s.reg 2#5)
    (code : AddCode s)
    (canonical : ∀ side i, Crypto.BlsG1Add.inputValue
      (Crypto.BlsG1Add.Standard.RISCV64.layout s) s.mem side i < modulus)
    (pc : s.pc = addBase entry.pc) :
    let r := add_workspace_resources s rights sp ra first second output code canonical
    let c := Crypto.BlsG1Add.Standard.RISCV64.clipped r
    let sc := Crypto.BlsG1Add.Standard.RISCV64.scopeAt s
    ∃ out events, Crypto.RISCV64.Linked.Replay (imagesAt entry) s events out ∧
      Crypto.BlsG1Add.Standard.RISCV64.Transcript c (Crypto.BlsFp6Mul.RISCV64.view sc out) events ∧
      pointValue out.mem (s.reg 2#5) =
        Crypto.BlsG1Add.reference (readPoint s.mem (s.reg 2#5 + 288#64))
          (readPoint s.mem (s.reg 2#5 + 144#64)) ∧
      Crypto.BlsG1Double.Standard.RISCV64.ReturnFacts s out ∧ out.reg 10#5 = 0#64 ∧
      (∀ p, ¬sc.exclusive p → out.mem.cells p = s.mem.cells p) := by
  dsimp only
  let r := add_workspace_resources s rights sp ra first second output code canonical
  let c := Crypto.BlsG1Add.Standard.RISCV64.clipped r
  let sc := Crypto.BlsG1Add.Standard.RISCV64.scopeAt s
  have seen : c.cpu = Crypto.BlsFp6Mul.RISCV64.view sc s := rfl
  have placement : c.cpu.pc = addBase entry.pc := pc
  obtain ⟨out,events,path,trace,result,frame⟩ := add_child_transcript entry s c sc seen placement
  have val := add_value_restored s out (Crypto.BlsFp6Mul.RISCV64.view sc out) c sc seen rfl result
  have caller := result.caller
  have status := result.status
  rw [seen] at caller
  have actualCaller : Crypto.BlsG1Double.Standard.RISCV64.ReturnFacts s out :=
    ⟨by simpa only [Crypto.BlsFp6Mul.RISCV64.view_pc, Crypto.BlsFp6Mul.RISCV64.view_register] using caller.pc,
     by simpa only [Crypto.BlsFp6Mul.RISCV64.view_register] using caller.sp,
     fun i => by simpa only [Crypto.BlsFp6Mul.RISCV64.view_register] using caller.saved i⟩
  have actualStatus : out.reg 10#5 = 0#64 := by
    simpa only [Crypto.BlsFp6Mul.RISCV64.view_register] using status
  have actualValue : pointValue out.mem (s.reg 2#5) =
      Crypto.BlsG1Add.reference (readPoint s.mem (s.reg 2#5 + 288#64))
        (readPoint s.mem (s.reg 2#5 + 144#64)) := by
    change pointValue out.mem (s.reg 12#5) =
      Crypto.BlsG1Add.reference (readPoint s.mem (s.reg 10#5)) (readPoint s.mem (s.reg 11#5)) at val
    rw [first, second, output] at val
    exact val
  exact ⟨out,events,path,trace,actualValue,actualCaller,actualStatus,frame⟩

#print axioms add_workspace_child
#print axioms double_workspace_child
end Crypto.BlsG1Mul.Standard.RISCV64
