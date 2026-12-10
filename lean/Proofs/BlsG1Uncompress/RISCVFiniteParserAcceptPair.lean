import Proofs.BlsG1Uncompress.RISCVFiniteParserAccept
import Proofs.BlsFpFromBytes.RISCVStandardTrace

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFp6Mul.RISCV64 (view)

/-- Paired parser acceptance includes the actual nested multiplier on full caller states. -/
theorem finite_parser_accept_paired {base : Addr} {s t : CPU} {es et : List (List Access)}
    (accessS : FiniteCopyAccess s) (accessT : FiniteCopyAccess t)
    (ps : FiniteParserPlacement base s) (pt : FiniteParserPlacement base t)
    (rs : Replay base s es (finiteParserEntered base s))
    (rt : Replay base t et (finiteParserEntered base t))
    (sameStack : s.reg 2#5 = t.reg 2#5)
    (goodS : (parserChild (finite_parser_caller accessS ps rs)).valid)
    (goodT : (parserChild (finite_parser_caller accessT pt rt)).valid) :
    ∃ a b d x y z firstS secondS outS firstT secondT outT,
      Crypto.Poly1305.RISCV64.Replay Crypto.BlsFpFromBytes.Standard.riscvInstructions (parserTarget base)
        (finiteParserEntered base s) Crypto.BlsFpFromBytes.StandardRISCV64.transfer a firstS ∧
      Crypto.Poly1305.RISCV64.Replay Crypto.BlsFpMul.Standard.riscvInstructions
        (Crypto.BlsFpFromBytes.StandardRISCV64.multiplyBase (parserTarget base)) firstS
        Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode b secondS ∧
      Crypto.Poly1305.RISCV64.Replay Crypto.BlsFpFromBytes.Standard.riscvInstructions (parserTarget base)
        secondS (Crypto.BlsFpFromBytes.StandardRISCV64.tail 0) d outS ∧
      Crypto.Poly1305.RISCV64.Replay Crypto.BlsFpFromBytes.Standard.riscvInstructions (parserTarget base)
        (finiteParserEntered base t) Crypto.BlsFpFromBytes.StandardRISCV64.transfer x firstT ∧
      Crypto.Poly1305.RISCV64.Replay Crypto.BlsFpMul.Standard.riscvInstructions
        (Crypto.BlsFpFromBytes.StandardRISCV64.multiplyBase (parserTarget base)) firstT
        Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode y secondT ∧
      Crypto.Poly1305.RISCV64.Replay Crypto.BlsFpFromBytes.Standard.riscvInstructions (parserTarget base)
        secondT (Crypto.BlsFpFromBytes.StandardRISCV64.tail 0) z outT ∧
      a ++ b ++ d = x ++ y ++ z ∧
      outS.reg 10#5 = 0#64 ∧ outT.reg 10#5 = 0#64 ∧
      outS.pc = parserResume base ∧ outT.pc = parserResume base ∧
      Crypto.BlsFpFromBytes.StandardRISCV64.finished (parserChild (finite_parser_caller accessS ps rs)).cpu =
        view (Crypto.BlsFpFromBytes.StandardRISCV64.scope (parserTarget base) (parserChild (finite_parser_caller accessS ps rs)).cpu) outS ∧
      Crypto.BlsFpFromBytes.StandardRISCV64.finished (parserChild (finite_parser_caller accessT pt rt)).cpu =
        view (Crypto.BlsFpFromBytes.StandardRISCV64.scope (parserTarget base) (parserChild (finite_parser_caller accessT pt rt)).cpu) outT := by
  let left := finite_parser_caller accessS ps rs
  let right := finite_parser_caller accessT pt rt
  let ca := parserChild left
  let cb := parserChild right
  have ra := finite_parser_registers base s accessS
  have rb := finite_parser_registers base t accessT
  have same : Crypto.BlsFpFromBytes.StandardRISCV64.SamePublic ca cb := by
    dsimp only [Crypto.BlsFpFromBytes.StandardRISCV64.SamePublic, ca, cb, parserChild]
    simp only [Crypto.BlsFpFromBytes.StandardRISCV64.inputRegion,
      Crypto.BlsFpFromBytes.StandardRISCV64.outputRegion, Crypto.BlsFp6Mul.RISCV64.view_register,
      ra.1, ra.2.1, ra.2.2.1, ra.2.2.2.1,
      rb.1, rb.2.1, rb.2.2.1, rb.2.2.2.1, sameStack, true_and]
    exact ⟨fun _ => goodT, fun _ => goodS⟩
  have readyA := Crypto.BlsFpFromBytes.StandardRISCV64.call_ready ca goodS
  have readyB := Crypto.BlsFpFromBytes.StandardRISCV64.call_ready cb goodT
  obtain ⟨wa, ma⟩ := readyA.native_mul
  obtain ⟨wb, mb⟩ := readyB.native_mul
  obtain ⟨a, b, d, pathA⟩ := Crypto.BlsFpFromBytes.StandardRISCV64.accept_replay ca goodS readyA wa ma
  obtain ⟨x, y, z, pathB⟩ := Crypto.BlsFpFromBytes.StandardRISCV64.accept_replay cb goodT readyB wb mb
  have traces := Crypto.BlsFpFromBytes.StandardRISCV64.public_accept same goodS goodT pathA pathB
  obtain ⟨firstS, secondS, outS, p1, p2, p3, seenS, _⟩ := standard_parser_accept_restore ca pathA (parserChild_seen left)
  obtain ⟨firstT, secondT, outT, q1, q2, q3, seenT, _⟩ := standard_parser_accept_restore cb pathB (parserChild_seen right)
  have outA := parser_accept_return left goodS seenS
  have outB := parser_accept_return right goodT seenT
  exact ⟨a, b, d, x, y, z, firstS, secondS, outS, firstT, secondT, outT,
    p1, p2, p3, q1, q2, q3, traces, outA.1, outB.1,
    outA.2.1.trans ra.2.2.2.1, outB.2.1.trans rb.2.2.2.1, seenS, seenT⟩

end Crypto.BlsG1Uncompress.RISCV64
