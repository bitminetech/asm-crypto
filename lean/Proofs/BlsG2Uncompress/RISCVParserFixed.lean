import Proofs.BlsG2Uncompress.RISCVParserStep

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp2Add (Element)
open Crypto.BlsG2Uncompress.ARM64 (readMemoryBytes)

variable {base : Addr} {s t a b u v : CPU} {high : Bool} {events : List (List Access)}

open Crypto.BlsFpFromBytes.StandardRISCV64 (rejectProgram transfer tail)
open Crypto.BlsFpMul.RISCV64.StandardCall (stagedCode)
open Crypto.RISCV64 (Reg)

def Fixed (s t : CPU) : Prop := ∀ r ∈ ([3#5, 4#5] : List Reg), t.reg r = s.reg r

theorem Fixed.trans (h : Fixed s t) (k : Fixed t u) : Fixed s u :=
  fun r hr => (k r hr).trans (h r hr)

theorem poly_fixed {bytes ops} (run : Crypto.Poly1305.RISCV64.Replay bytes base s ops events t)
    (check : ∀ r ∈ ([3#5, 4#5] : List Reg), ∀ op ∈ ops, op.target ≠ some r) : Fixed s t :=
  fun r hit => run.keeps_register r (check r hit)

set_option maxRecDepth 46000 in
set_option maxHeartbeats 7000000 in
theorem parser_product_fixed :
    ∀ r ∈ ([3#5, 4#5] : List Reg), ∀ op ∈ stagedCode, op.target ≠ some r := by
  decide +kernel

theorem ParserRun.fixed (run : ParserRun base s events t) : Fixed s t := by
  cases run with
  | reject path => exact poly_fixed path (by decide +kernel)
  | accept start mul finish =>
    exact ((poly_fixed start (by decide +kernel)).trans (poly_fixed mul parser_product_fixed)).trans
      (poly_fixed finish (by decide +kernel))

theorem ParserStep.fixed (step : ParserStep base high s events t)
    (ready : WrapperReady base s) : Fixed s t := by
  cases step with
  | checked path _ branch _ =>
    exact path.fixed.trans (branch.fixed (ready.advance path.stable).image)

#print axioms Fixed.trans
#print axioms poly_fixed
#print axioms parser_product_fixed
#print axioms ParserRun.fixed
#print axioms ParserStep.fixed

end Crypto.BlsG2Uncompress.RISCV64
