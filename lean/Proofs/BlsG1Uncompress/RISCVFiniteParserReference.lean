import Proofs.BlsG1Uncompress.RISCVFiniteParserReplay
import Proofs.BlsG1Uncompress.RISCVParserStandardView
import Proofs.BlsG1Uncompress.ReferenceAgreement

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFpMul.RISCV64 (readLimbs)

attribute [local irreducible] finiteParserEntered finiteParserSetup finitePrepared
  Crypto.BlsFp2Sgn0.RISCV64.execute Crypto.BlsFp12Conjugate.RISCV64.runCopy

theorem parser_child_encoding (base : Addr) (s : CPU) (access : FiniteCopyAccess s)
    (h : StandardParserCaller (parserTarget base) (finiteParserEntered base s)) :
    (readLimbs (parserChild h).cpu.mem
      (Crypto.BlsFpFromBytes.StandardRISCV64.inputRegion (parserChild h).cpu).base).bytes =
      (Crypto.BlsFpNeg.ARM64.readWords s.mem (s.reg 9#5)).bytes.set 0
        ((Crypto.BlsFpNeg.ARM64.readWords s.mem (s.reg 9#5)).bytes[0] &&& 0x1f) := by
  have encoded := finite_parser_encoding base s access
  change (readLimbs (finiteParserEntered base s).mem ((finiteParserEntered base s).reg 10#5)).bytes = _ at encoded
  simpa only [parserChild, Crypto.BlsFpFromBytes.StandardRISCV64.inputRegion,
    Crypto.BlsFp6Mul.RISCV64.view_register, Crypto.BlsFp6Mul.RISCV64.view_mem,
    readLimbs, Crypto.BlsFp6Mul.RISCV64.restricted_read64] using encoded

theorem parser_child_rejection_reference (base : Addr) (s : CPU) (access : FiniteCopyAccess s)
    (h : StandardParserCaller (parserTarget base) (finiteParserEntered base s))
    (bad : ¬(parserChild h).valid) :
    let bytes := (Crypto.BlsFpNeg.ARM64.readWords s.mem (s.reg 9#5)).bytes
    Crypto.BlsFpFromBytes.reference (bytes.set 0 (bytes[0] &&& 0x1f)) = none := by
  unfold Crypto.BlsFpFromBytes.StandardRISCV64.Invocation.valid at bad
  rw [parser_child_encoding base s access h] at bad
  exact Crypto.BlsFpFromBytes.reference_invalid _ (Nat.le_of_not_gt bad)

end Crypto.BlsG1Uncompress.RISCV64
