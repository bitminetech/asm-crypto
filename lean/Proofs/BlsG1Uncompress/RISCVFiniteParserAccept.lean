import Proofs.BlsG1Uncompress.RISCVFiniteParserPlacement
import Proofs.BlsG1Uncompress.RISCVParserStandardRestore
import Proofs.BlsFpFromBytes.RISCVStandardPrepared
import Proofs.BlsFpFromBytes.RISCVStandardResult
import Proofs.BlsG1Uncompress.RISCVFiniteParserReference

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFp6Mul.RISCV64 (view)

/-- The parser acceptance path and its actual multiply execute on the full caller memory. -/
theorem finite_parser_accept {base : Addr} {s : CPU} {frontEvents : List (List Access)}
    (access : FiniteCopyAccess s) (placement : FiniteParserPlacement base s)
    (run : Replay base s frontEvents (finiteParserEntered base s))
    (valid : (parserChild (finite_parser_caller access placement run)).valid) :
    ∃ a b d first second out,
      Crypto.Poly1305.RISCV64.Replay Crypto.BlsFpFromBytes.Standard.riscvInstructions (parserTarget base)
        (finiteParserEntered base s) Crypto.BlsFpFromBytes.StandardRISCV64.transfer a first ∧
      Crypto.Poly1305.RISCV64.Replay Crypto.BlsFpMul.Standard.riscvInstructions
        (Crypto.BlsFpFromBytes.StandardRISCV64.multiplyBase (parserTarget base)) first
        Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode b second ∧
      Crypto.Poly1305.RISCV64.Replay Crypto.BlsFpFromBytes.Standard.riscvInstructions (parserTarget base) second
        (Crypto.BlsFpFromBytes.StandardRISCV64.tail 0) d out ∧
      Crypto.BlsFpFromBytes.StandardRISCV64.finished (parserChild (finite_parser_caller access placement run)).cpu =
        view (Crypto.BlsFpFromBytes.StandardRISCV64.scope (parserTarget base)
          (parserChild (finite_parser_caller access placement run)).cpu) out ∧
      (∀ p, ¬(Crypto.BlsFpFromBytes.StandardRISCV64.scope (parserTarget base)
        (parserChild (finite_parser_caller access placement run)).cpu).exclusive p →
          out.mem.cells p = (finiteParserEntered base s).mem.cells p) := by
  let caller := finite_parser_caller access placement run
  let child := parserChild caller
  have ready := Crypto.BlsFpFromBytes.StandardRISCV64.call_ready child valid
  obtain ⟨w, returned⟩ := ready.native_mul
  obtain ⟨a, b, d, path⟩ := Crypto.BlsFpFromBytes.StandardRISCV64.accept_replay child valid ready w returned
  obtain ⟨first, second, out, pre, inner, tail, seen, frame⟩ :=
    standard_parser_accept_restore child path (parserChild_seen caller)
  exact ⟨a, b, d, first, second, out, pre, inner, tail, seen, frame⟩


attribute [local irreducible] finiteParserEntered finiteParserSetup finitePrepared
  Crypto.BlsFp2Sgn0.RISCV64.execute Crypto.BlsFp12Conjugate.RISCV64.runCopy
  Crypto.BlsFpFromBytes.StandardRISCV64.finished

set_option maxHeartbeats 1000000 in
theorem parser_accept_output {base : Addr} {actual out : CPU}
    (h : StandardParserCaller base actual) (valid : (parserChild h).valid)
    (seen : Crypto.BlsFpFromBytes.StandardRISCV64.finished (parserChild h).cpu =
      view (Crypto.BlsFpFromBytes.StandardRISCV64.scope base (parserChild h).cpu) out) :
    ∀ decoded, Crypto.BlsFpFromBytes.reference
      (Crypto.BlsFpMul.RISCV64.readLimbs actual.mem
        (Crypto.BlsFpFromBytes.StandardRISCV64.inputRegion actual).base).bytes = some decoded →
    Crypto.BlsFpFromBytes.StandardRISCV64.encode (Crypto.BlsFpMul.RISCV64.readLimbs out.mem
      (Crypto.BlsFpFromBytes.StandardRISCV64.outputRegion actual).base) = decoded := by
  let c := parserChild h
  have ready := Crypto.BlsFpFromBytes.StandardRISCV64.call_ready c valid
  obtain ⟨w, returned⟩ := ready.native_mul
  obtain ⟨a, b, d, path⟩ := Crypto.BlsFpFromBytes.StandardRISCV64.accept_replay c valid ready w returned
  have result := Crypto.BlsFpFromBytes.StandardRISCV64.accept_result c valid ready path returned
    (Crypto.RISCV64.BorrowAgreement.refl _ _)
  intro decoded expected
  have inBytes : Crypto.BlsFpFromBytes.StandardRISCV64.inputBytes c =
      (Crypto.BlsFpMul.RISCV64.readLimbs actual.mem
        (Crypto.BlsFpFromBytes.StandardRISCV64.inputRegion actual).base).bytes := by
    simp only [Crypto.BlsFpFromBytes.StandardRISCV64.inputBytes, c, parserChild,
      parser_input_region_view, Crypto.BlsFp6Mul.RISCV64.view_mem,
      Crypto.BlsFpMul.RISCV64.readLimbs, Crypto.BlsFp6Mul.RISCV64.restricted_read64]
  have matched : Crypto.BlsFpFromBytes.reference (Crypto.BlsFpFromBytes.StandardRISCV64.inputBytes c) = some decoded := by
    rw [inBytes]; exact expected
  have output := result.2.1.1 decoded matched
  rw [seen] at output
  simpa only [c, parserChild, parser_output_region_view, Crypto.BlsFp6Mul.RISCV64.view_mem,
    Crypto.BlsFpMul.RISCV64.readLimbs, Crypto.BlsFp6Mul.RISCV64.restricted_read64] using output


set_option maxHeartbeats 1000000 in
theorem parser_accept_return {base : Addr} {actual out : CPU}
    (h : StandardParserCaller base actual) (valid : (parserChild h).valid)
    (seen : Crypto.BlsFpFromBytes.StandardRISCV64.finished (parserChild h).cpu =
      view (Crypto.BlsFpFromBytes.StandardRISCV64.scope base (parserChild h).cpu) out) :
    out.reg 10#5 = 0#64 ∧ out.pc = actual.reg 1#5 ∧ out.reg 2#5 = actual.reg 2#5 := by
  let c := parserChild h
  have ready := Crypto.BlsFpFromBytes.StandardRISCV64.call_ready c valid
  obtain ⟨w, returned⟩ := ready.native_mul
  obtain ⟨a, b, d, path⟩ := Crypto.BlsFpFromBytes.StandardRISCV64.accept_replay c valid ready w returned
  have result := Crypto.BlsFpFromBytes.StandardRISCV64.accept_result c valid ready path returned
    (Crypto.RISCV64.BorrowAgreement.refl _ _)
  have status := congrArg (fun u : CPU => u.reg 10#5) seen
  have pc := congrArg (fun u : CPU => u.pc) seen
  have stack := congrArg (fun u : CPU => u.reg 2#5) seen
  simp only [Crypto.BlsFp6Mul.RISCV64.view_register, Crypto.BlsFp6Mul.RISCV64.view_pc] at status pc stack
  have inputReg (r : Crypto.RISCV64.Reg) : c.cpu.reg r = actual.reg r := by
    exact Crypto.BlsFp6Mul.RISCV64.view_register _ _ _
  have good : Crypto.BlsFpFromBytes.status (Crypto.BlsFpFromBytes.StandardRISCV64.inputBytes c) = 0#64 :=
    Crypto.BlsFpFromBytes.status_valid _ valid
  exact ⟨status.symm.trans (result.1.trans good), pc.symm.trans (result.2.2.1.trans (inputReg _)),
    stack.symm.trans (result.2.2.2.1.trans (inputReg _))⟩



theorem parser_accept_saved {base : Addr} {actual out : CPU}
    (h : StandardParserCaller base actual) (valid : (parserChild h).valid)
    (seen : Crypto.BlsFpFromBytes.StandardRISCV64.finished (parserChild h).cpu =
      view (Crypto.BlsFpFromBytes.StandardRISCV64.scope base (parserChild h).cpu) out) :
    ∀ i : Fin 13, out.reg (Crypto.BlsFpCanonical.RISCV64.savedReg i) = actual.reg (Crypto.BlsFpCanonical.RISCV64.savedReg i) := by
  let c := parserChild h
  have ready := Crypto.BlsFpFromBytes.StandardRISCV64.call_ready c valid
  obtain ⟨w, returned⟩ := ready.native_mul
  obtain ⟨a, b, d, path⟩ := Crypto.BlsFpFromBytes.StandardRISCV64.accept_replay c valid ready w returned
  have result := Crypto.BlsFpFromBytes.StandardRISCV64.accept_result c valid ready path returned
    (Crypto.RISCV64.BorrowAgreement.refl _ _)
  intro i
  have fact := result.2.2.2.2.1 i
  have reg := congrArg (fun u : CPU => u.reg (Crypto.BlsFpCanonical.RISCV64.savedReg i)) seen
  simp only [Crypto.BlsFp6Mul.RISCV64.view_register] at reg
  exact reg.symm.trans (fact.trans (Crypto.BlsFp6Mul.RISCV64.view_register _ _ _))

set_option maxHeartbeats 1000000 in
theorem finite_parser_accept_output {base : Addr} {s out : CPU} {frontEvents : List (List Access)}
    (access : FiniteCopyAccess s) (placement : FiniteParserPlacement base s)
    (run : Replay base s frontEvents (finiteParserEntered base s))
    (valid : (parserChild (finite_parser_caller access placement run)).valid)
    (seen : Crypto.BlsFpFromBytes.StandardRISCV64.finished (parserChild (finite_parser_caller access placement run)).cpu =
      view (Crypto.BlsFpFromBytes.StandardRISCV64.scope (parserTarget base)
        (parserChild (finite_parser_caller access placement run)).cpu) out) :
    ∀ (decoded : Crypto.BlsFpNeg.FieldElement),
      Crypto.BlsFpFromBytes.reference ((Crypto.BlsFpNeg.ARM64.readWords s.mem (s.reg 9#5)).bytes.set 0
        ((Crypto.BlsFpNeg.ARM64.readWords s.mem (s.reg 9#5)).bytes[0]'(by decide) &&& 0x1f) (by decide)) = some decoded →
    Crypto.BlsFpFromBytes.StandardRISCV64.encode (Crypto.BlsFpMul.RISCV64.readLimbs out.mem (s.reg 2#5)) = decoded := by
  intro decoded expected
  let caller := finite_parser_caller access placement run
  have encoding := finite_parser_encoding base s access
  change (Crypto.BlsFpMul.RISCV64.readLimbs (finiteParserEntered base s).mem
    ((finiteParserEntered base s).reg 10#5)).bytes = _ at encoding
  have supplied : Crypto.BlsFpFromBytes.reference
      (Crypto.BlsFpMul.RISCV64.readLimbs (finiteParserEntered base s).mem
        (Crypto.BlsFpFromBytes.StandardRISCV64.inputRegion (finiteParserEntered base s)).base).bytes = some decoded := by
    change Crypto.BlsFpFromBytes.reference
      (Crypto.BlsFpMul.RISCV64.readLimbs (finiteParserEntered base s).mem ((finiteParserEntered base s).reg 10#5)).bytes = _
    rw [encoding]; exact expected
  have resultOut := parser_accept_output (out := out) caller valid seen decoded supplied
  rw [Crypto.BlsFpFromBytes.StandardRISCV64.outputRegion, (finite_parser_registers base s access).2.1] at resultOut
  exact resultOut

end Crypto.BlsG1Uncompress.RISCV64
