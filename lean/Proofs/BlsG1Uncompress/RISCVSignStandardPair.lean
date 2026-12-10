import Proofs.BlsG1Uncompress.RISCVSignStandardView

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFp6Mul.RISCV64 (view)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpSignBit.RISCV64.StandardCall
open Crypto.BlsFpCanonical.RISCV64.StandardCall (savedReg)

theorem sign_standard_paired {base callerBase : Addr} {s t : CPU}
    {children : List (List (Array UInt8) × Addr)}
    (hs : StandardSignCaller base s) (ht : StandardSignCaller base t)
    (stack : s.reg 2#5 = t.reg 2#5)
    (input : (inputRegion s).base = (inputRegion t).base)
    (output : (outputRegion s).base = (outputRegion t).base)
    (link : s.reg 1#5 = t.reg 1#5)
    (signMember : (Crypto.BlsFpSignBit.Standard.riscvInstructions, base) ∈ children)
    (canonicalMember : (Crypto.BlsFpCanonical.Standard.riscvInstructions, canonicalBase base) ∈ children)
    (mulMember : (Crypto.BlsFpMul.Standard.riscvInstructions,
      Crypto.BlsFpCanonical.RISCV64.StandardCall.multiplyBase (canonicalBase base)) ∈ children) :
    ∃ events outS outT,
      LinkedReplay callerBase children s events outS ∧ LinkedReplay callerBase children t events outT ∧
      outS.mem.read64 (outputRegion s).base = Crypto.BlsFpSignBit.reference (readLimbs s.mem (inputRegion s).base).bytes ∧
      outT.mem.read64 (outputRegion t).base = Crypto.BlsFpSignBit.reference (readLimbs t.mem (inputRegion t).base).bytes ∧
      outS.reg 10#5 = 0#64 ∧ outT.reg 10#5 = 0#64 ∧
      outS.pc = s.reg 1#5 ∧ outT.pc = t.reg 1#5 ∧ outS.reg 2#5 = s.reg 2#5 ∧ outT.reg 2#5 = t.reg 2#5 ∧
      (∀ i : Fin 13, outS.reg (savedReg i) = s.reg (savedReg i)) ∧
      (∀ i : Fin 13, outT.reg (savedReg i) = t.reg (savedReg i)) ∧
      (∀ p, ¬(scope base (signChild hs).cpu).exclusive p → outS.mem.cells p = s.mem.cells p) ∧
      (∀ p, ¬(scope base (signChild ht).cpu).exclusive p → outT.mem.cells p = t.mem.cells p) := by
  let a := signChild hs
  let b := signChild ht
  have same : SamePublic a b := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [a, b, signChild, Crypto.BlsFp6Mul.RISCV64.view_register] using stack
    · simpa only [a, b, signChild, sign_view_regions] using input
    · simpa only [a, b, signChild, sign_view_regions] using output
    · simpa only [a, b, signChild, Crypto.BlsFp6Mul.RISCV64.view_register] using link
  obtain ⟨a₀, a₁, a₂, a₃, a₄, pathA⟩ := a.native_path
  obtain ⟨b₀, b₁, b₂, b₃, b₄, pathB⟩ := b.native_path
  have trace := public_trace same pathA pathB
  obtain ⟨outS, runS, seenS, frameS⟩ := sign_standard_restore a pathA (signChild_seen hs) signMember canonicalMember mulMember
  obtain ⟨outT, runT, seenT, frameT⟩ := sign_standard_restore b pathB (signChild_seen ht) signMember canonicalMember mulMember
  have outputS := a.signed_word pathA.product.choose_spec pathA.result
  have outputT := b.signed_word pathB.product.choose_spec pathB.result
  have retS := a.return_facts pathA.product.choose_spec pathA.result
  have retT := b.return_facts pathB.product.choose_spec pathB.result
  have factsS := And.intro retS.statusCode (And.intro retS.pc (And.intro retS.sp retS.saved))
  have factsT := And.intro retT.statusCode (And.intro retT.pc (And.intro retT.sp retT.saved))
  rw [seenS] at outputS factsS
  rw [seenT] at outputT factsT
  have valueS : outS.mem.read64 (outputRegion s).base = Crypto.BlsFpSignBit.reference (readLimbs s.mem (inputRegion s).base).bytes := by
    simpa only [a, signChild, sign_view_regions, Crypto.BlsFp6Mul.RISCV64.view_mem,
      Crypto.BlsFp6Mul.RISCV64.restricted_read64, readLimbs] using outputS
  have valueT : outT.mem.read64 (outputRegion t).base = Crypto.BlsFpSignBit.reference (readLimbs t.mem (inputRegion t).base).bytes := by
    simpa only [b, signChild, sign_view_regions, Crypto.BlsFp6Mul.RISCV64.view_mem,
      Crypto.BlsFp6Mul.RISCV64.restricted_read64, readLimbs] using outputT
  have eqS : outS.reg 10#5 = 0#64 ∧ outS.pc = s.reg 1#5 ∧ outS.reg 2#5 = s.reg 2#5 ∧
      ∀ i : Fin 13, outS.reg (savedReg i) = s.reg (savedReg i) := by
    simpa only [a, signChild, Crypto.BlsFp6Mul.RISCV64.view_pc, Crypto.BlsFp6Mul.RISCV64.view_register] using
      factsS
  have eqT : outT.reg 10#5 = 0#64 ∧ outT.pc = t.reg 1#5 ∧ outT.reg 2#5 = t.reg 2#5 ∧
      ∀ i : Fin 13, outT.reg (savedReg i) = t.reg (savedReg i) := by
    simpa only [b, signChild, Crypto.BlsFp6Mul.RISCV64.view_pc, Crypto.BlsFp6Mul.RISCV64.view_register] using
      factsT
  change a₀ ++ a₁ ++ a₂ ++ a₃ ++ a₄ = b₀ ++ b₁ ++ b₂ ++ b₃ ++ b₄ at trace
  rw [← trace] at runT
  exact ⟨_, outS, outT, runS, runT, valueS, valueT, eqS.1, eqT.1, eqS.2.1, eqT.2.1,
    eqS.2.2.1, eqT.2.2.1, eqS.2.2.2, eqT.2.2.2, frameS, frameT⟩

end Crypto.BlsG1Uncompress.RISCV64
