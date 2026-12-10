import Proofs.BlsG1Uncompress.RISCVCubeStandardPlacement
import Proofs.BlsG1Uncompress.RISCVMulStandardRestore

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (PublicFlow)
open Crypto.BlsFpMul.RISCV64.StandardCall (initialRegisters resultRegion encoded expected scope)

theorem cube_standard_public (base : Addr) (s t : CPU) (stack : s.reg 2#5 = t.reg 2#5) :
    PublicFlow initialRegisters (cubeStandardEntered base s) (cubeStandardEntered base t) := by
  have left := cube_standard_entered base s
  have right := cube_standard_entered base t
  constructor
  · exact left.1.trans right.1.symm
  · intro r member
    simp only [initialRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with h | h | h | h | h | h <;> subst r
    · simp only [Crypto.RISCV64.reg_zero]
    · exact left.2.1.trans right.2.1.symm
    · exact left.2.2.1.trans (stack.trans right.2.2.1.symm)
    · exact left.2.2.2.1.trans ((congrArg (fun x => x + 144#64) stack).trans right.2.2.2.1.symm)
    · exact left.2.2.2.2.1.trans (stack.trans right.2.2.2.2.1.symm)
    · exact left.2.2.2.2.2.1.trans ((congrArg (fun x => x + 48#64) stack).trans right.2.2.2.2.2.1.symm)

theorem cube_standard_paired {base : Addr} {s t : CPU}
    (hs : CubeStandardPlacement base s) (ht : CubeStandardPlacement base t)
    (stack : s.reg 2#5 = t.reg 2#5) :
    ∃ events outS outT,
      Crypto.Poly1305.RISCV64.Replay Crypto.BlsFpMul.Standard.riscvInstructions (cubeStandardTarget base)
        (cubeStandardEntered base s) Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode events outS ∧
      Crypto.Poly1305.RISCV64.Replay Crypto.BlsFpMul.Standard.riscvInstructions (cubeStandardTarget base)
        (cubeStandardEntered base t) Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode events outT ∧
      encoded (Crypto.BlsFpMul.RISCV64.readLimbs outS.mem (resultRegion (cubeStandardEntered base s)).base) =
        expected (cubeStandardEntered base s) ∧
      encoded (Crypto.BlsFpMul.RISCV64.readLimbs outT.mem (resultRegion (cubeStandardEntered base t)).base) =
        expected (cubeStandardEntered base t) ∧
      outS.reg 10 = 0 ∧ outT.reg 10 = 0 ∧ outS.pc = cubeStandardResume base ∧ outT.pc = cubeStandardResume base ∧
      (∀ p, ¬(scope (cubeStandardTarget base) (mulChild (cube_standard_caller hs)).cpu).exclusive p →
        outS.mem.cells p = (cubeStandardEntered base s).mem.cells p) ∧
      (∀ p, ¬(scope (cubeStandardTarget base) (mulChild (cube_standard_caller ht)).cpu).exclusive p →
        outT.mem.cells p = (cubeStandardEntered base t).mem.cells p) ∧
      outS.reg 2 = s.reg 2#5 ∧ outT.reg 2 = t.reg 2#5 ∧
      (∀ r ∈ Crypto.BlsFpMul.RISCV64.StandardCall.stableRegisters ++ Crypto.Kzg.FrMul.RISCV64.saveRegs,
        outS.reg r = (cubeStandardEntered base s).reg r) ∧
      (∀ r ∈ Crypto.BlsFpMul.RISCV64.StandardCall.stableRegisters ++ Crypto.Kzg.FrMul.RISCV64.saveRegs,
        outT.reg r = (cubeStandardEntered base t).reg r) := by
  obtain ⟨events, outS, outT, ps, pt, rs, rt, ss, st, pcs, pct, fs, ft, spS, spT, savedS, savedT⟩ :=
    standard_mul_paired (cube_standard_caller hs) (cube_standard_caller ht) (cube_standard_public base s t stack)
  have linkS : (cubeStandardEntered base s).reg 1 = cubeStandardResume base := (cube_standard_entered base s).2.1
  have linkT : (cubeStandardEntered base t).reg 1 = cubeStandardResume base := (cube_standard_entered base t).2.1
  exact ⟨events, outS, outT, ps, pt, rs, rt, ss, st, pcs.trans linkS, pct.trans linkT, fs, ft, spS.trans (cube_standard_entered base s).2.2.1, spT.trans (cube_standard_entered base t).2.2.1, savedS, savedT⟩

end Crypto.BlsG1Uncompress.RISCV64
