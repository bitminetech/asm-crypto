import Proofs.BlsFpPow.RISCVMulRound
import Proofs.BlsFpPow.RISCVPublicBasics

namespace Crypto.BlsFpPow.RISCV64

open Crypto.RISCV64 (Addr CPU Access)

theorem call_public {base : Addr} {a b : Invocation base} (same : SamePublic a b)
    (site : Site) {s t : CPU} {d x y : Slot} (left : ProductOperands a site s d x y)
    (right : ProductOperands b site t d x y) (pcS : s.pc = callAddress base site) (pcT : t.pc = callAddress base site) :
    productEvents base site s = productEvents base site t := by
  rw [productEvents, productEvents, pcS, pcT, product_public site same.stack left right]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4500000 in
theorem accumulator_public {base : Addr} {a b : Invocation base} (same : SamePublic a b)
    {s t sa tb : CPU} {power factor : Nat} (left : Accumulator a s power) (right : Accumulator b t power)
    (site : Site) (y : Slot) {addrS addrT : Addr} {len : Nat}
    (setupS : RoundArguments s sa addrS len) (setupT : RoundArguments t tb addrT len)
    (rightS : addrS = (slot a.cpu y).base) (rightT : addrT = (slot b.cpu y).base)
    (wordS : (slotWords a.cpu s y).value = tableValue a factor) (wordT : (slotWords b.cpu t y).value = tableValue b factor)
    {events : List (List Access)} (frontS : Serial base s events sa) (frontT : Serial base t events tb)
    (pcS : sa.pc = callAddress base site) (pcT : tb.pc = callAddress base site)
    (imagesS : Images base s) (imagesT : Images base t) :
    ∃ trace, trace.length = events.length + (Crypto.BlsFpMul.RISCV64.code.length + 1) ∧
      Native base s trace (childOutput base site sa) ∧ Native base t trace (childOutput base site tb) ∧
      Accumulator a (childOutput base site sa) (power + factor) ∧ Accumulator b (childOutput base site tb) (power + factor) ∧
      (childOutput base site sa).pc = returnAddress base site ∧ (childOutput base site tb).pc = returnAddress base site ∧
      (childOutput base site sa).reg 19#5 = s.reg 19#5 ∧ (childOutput base site tb).reg 19#5 = t.reg 19#5 := by
  obtain ⟨runS, valueS, retS, idxS⟩ := accumulator_call_exact a left site y setupS rightS wordS frontS pcS imagesS
  obtain ⟨runT, valueT, retT, idxT⟩ := accumulator_call_exact b right site y setupT rightT wordT frontT pcT imagesT
  have operandsS := (accumulator_operands a left site y setupS rightS).1
  have operandsT := (accumulator_operands b right site y setupT rightT).1
  have matched := call_public same site operandsS operandsT pcS pcT
  have shared : Native base t (events ++ productEvents base site sa) (childOutput base site tb) := by
    rw [matched]
    exact runT
  exact ⟨_, by rw [List.length_append, product_count], runS, shared, valueS, valueT, retS, retT, idxS, idxT⟩

end Crypto.BlsFpPow.RISCV64
