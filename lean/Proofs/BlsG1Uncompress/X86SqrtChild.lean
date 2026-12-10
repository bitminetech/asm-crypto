import Proofs.BlsG1Uncompress.X86SqrtFamily

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (Family LinkedReplay sumFamily)
open Crypto.BlsFpSqrt.X86_64.Standard (Invocation Native SamePublic SerialResult powerAt multiplyAt product_base)

def sqrtParserPart (fast : Bool) : Type :=
  if fast then ADXParserPart else StandardParserPart

def sqrtParserFamily (fast : Bool) (base : Val) : Family (sqrtParserPart fast) :=
  match fast with
  | false => standardParserFamily base
  | true => adxParserFamily base

def sqrtFamily (fast : Bool) (base : Val) : Family (Unit ⊕ Unit ⊕ sqrtParserPart fast) :=
  let child := afterCubeTarget base .sqrt
  sumFamily (sqrtWrapperFamily fast child)
    (sumFamily (powerWrapperFamily fast (powerAt fast child)) (sqrtParserFamily fast base))

private theorem baseline_sqrt_product (base : Val) :
    multiplyAt false (afterCubeTarget base .sqrt) = standardMultiplyAt base :=
  standard_sqrt_multiply_image base

private theorem adx_sqrt_product (base : Val) :
    multiplyAt true (afterCubeTarget base .sqrt) = adxMultiplyAt base :=
  adx_sqrt_multiply_image base

theorem baseline_product_path {base : Val} {rights : Authority} {s t : Cpu}
    {ops : List Instr} {events : List Event}
    (path : Crypto.BlsFpMul.X86_64.StandardCall.Replay (multiplyAt false (afterCubeTarget base .sqrt))
      rights s ops events t) :
    LinkedReplay (sqrtFamily false base) rights s events t := by
  rw [baseline_sqrt_product] at path
  exact ((standard_multiply_family path).sumRight _).sumRight _

theorem adx_product_path {base : Val} {rights : Authority} {s t : Cpu}
    {ops : List Instr} {events : List Event}
    (path : Crypto.BlsFpMul.X86_64.ADX.Replay (multiplyAt true (afterCubeTarget base .sqrt))
      rights s ops events t) :
    LinkedReplay (sqrtFamily true base) rights s events t := by
  rw [adx_sqrt_product] at path
  exact ((adx_multiply_family path).sumRight _).sumRight _

theorem linked_power {fast : Bool} {base power : Val} {rights : Authority}
    {s t : Cpu} {events : List Event}
    (path : Crypto.BlsFpPow.X86_64.Standard.Native fast power rights s events t)
    (atPower : power = powerAt fast (afterCubeTarget base .sqrt)) :
    LinkedReplay (sqrtFamily fast base) rights s events t := by
  induction path with
  | done => exact .nil _
  | wrapper first _ ih =>
    rw [atPower] at first
    exact (((power_wrapper_replay first).sumLeft _).sumRight _).append (ih atPower)
  | baseline first _ ih =>
    rw [atPower] at first
    rw [product_base] at first
    exact (baseline_product_path first).append (ih atPower)
  | accelerated first _ ih =>
    rw [atPower] at first
    rw [product_base] at first
    exact (adx_product_path first).append (ih atPower)

end Crypto.BlsG1Uncompress.X86_64
