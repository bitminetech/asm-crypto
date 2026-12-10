import Proofs.BlsG1Uncompress.RISCVFiniteParserAccept
import Proofs.BlsG1Uncompress.RISCVParserStatusReplay

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp6Mul.RISCV64 (view)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpFromBytes.StandardRISCV64 (inputRegion outputRegion)
open EthLib.Base.ByteOrder (ofLE toLE)

theorem parser_accept_bound {base : Addr} {actual out : CPU}
    (h : StandardParserCaller base actual) (valid : (parserChild h).valid)
    (seen : Crypto.BlsFpFromBytes.StandardRISCV64.finished (parserChild h).cpu =
      view (Crypto.BlsFpFromBytes.StandardRISCV64.scope base (parserChild h).cpu) out) :
    (readLimbs out.mem (outputRegion actual).base).value < Crypto.BlsFpNeg.modulus := by
  let input := (readLimbs actual.mem (inputRegion actual).base).bytes
  have sameInput : Crypto.BlsFpFromBytes.StandardRISCV64.inputBytes (parserChild h) = input := by
    simp only [Crypto.BlsFpFromBytes.StandardRISCV64.inputBytes, input, parserChild,
      parser_input_region_view, Crypto.BlsFp6Mul.RISCV64.view_mem, readLimbs,
      Crypto.BlsFp6Mul.RISCV64.restricted_read64]
  have good : Crypto.BlsFpFromBytes.inputValue input < Crypto.BlsFpNeg.modulus := by
    change Crypto.BlsFpFromBytes.inputValue (Crypto.BlsFpFromBytes.StandardRISCV64.inputBytes (parserChild h)) < _ at valid
    rwa [sameInput] at valid
  let value := Crypto.BlsFpMul.referenceValue (Crypto.BlsFpFromBytes.inputValue input) Crypto.BlsFpFromBytes.radixSquared
  have expected : Crypto.BlsFpFromBytes.reference input = some (toLE 48 value) :=
    Crypto.BlsFpFromBytes.reference_valid input good
  have output := parser_accept_output h valid seen (toLE 48 value) expected
  have eq := congrArg ofLE output
  change ofLE (readLimbs out.mem (outputRegion actual).base).bytes = ofLE (toLE 48 value) at eq
  rw [Crypto.BlsFpNeg.ofLE_words, EthLib.Base.ByteOrder.ofLE_toLE] at eq
  have lt : value < Crypto.BlsFpNeg.modulus := by
    exact Nat.mod_lt _ Crypto.BlsFpNeg.modulus_positive
  exact eq ▸ lt_of_le_of_lt (Nat.mod_le _ _) lt


theorem finite_parser_accept_square_bound {base : Addr} {s out : CPU} {frontEvents : List (List Crypto.RISCV64.Access)}
    (access : FiniteCopyAccess s) (placement : FiniteParserPlacement base s)
    (run : Replay base s frontEvents (finiteParserEntered base s))
    (valid : (parserChild (finite_parser_caller access placement run)).valid)
    (seen : Crypto.BlsFpFromBytes.StandardRISCV64.finished (parserChild (finite_parser_caller access placement run)).cpu =
      view (Crypto.BlsFpFromBytes.StandardRISCV64.scope (parserTarget base)
        (parserChild (finite_parser_caller access placement run)).cpu) out) :
    (readLimbs (Crypto.BlsFp2Sgn0.RISCV64.execute [StatusSite.parse.branch] out).mem
      ((Crypto.BlsFp2Sgn0.RISCV64.execute [StatusSite.parse.branch] out).reg 2#5)).value < Crypto.BlsFpNeg.modulus := by
  let caller := finite_parser_caller access placement run
  have bound := parser_accept_bound caller valid seen
  have ret := parser_accept_return caller valid seen
  have regs := finite_parser_registers base s access
  have route := route_status .parse out
  change (readLimbs out.mem ((finiteParserEntered base s).reg 11#5)).value < _ at bound
  rw [regs.2.1] at bound
  rw [route.memory, route.stack, ret.2.2, regs.2.2.1]
  exact bound

end Crypto.BlsG1Uncompress.RISCV64
