import Proofs.BlsFpPow.RISCVStandardAccumulatorValue

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.RISCV64 (Addr CPU Access)
open EthLib.Cryptography.Bls (Fp)

theorem active_call {base : Addr} (c : Invocation base) {s t : CPU} {power factor : Nat}
    {events : List (List Access)} {d x y : Slot} (current : ActiveAccumulator c s x power)
    (site : Site) {dest left right : Addr} {len : Nat} (setup : RoundArguments s t dest left right len)
    (dAddr : dest = (slot c.cpu d).base) (xAddr : left = (slot c.cpu x).base)
    (yAddr : right = (slot c.cpu y).base) (small : d.val ≤ 1) (dx : d ≠ x) (dy : d ≠ y)
    (rhs : (slotWords c.cpu s y).value = tableValue c factor)
    (before : Serial base s events t) (pc : t.pc = callAddress base site) (images : Images base s) :
    Native base s (events ++ productEvents base site t) (childOutput base site t) ∧
      ActiveAccumulator c (childOutput base site t) d (power + factor) ∧
      (childOutput base site t).pc = returnAddress base site ∧ (childOutput base site t).reg 19#5 = s.reg 19#5 := by
  have frame := current.frame.pure setup.stack setup.output setup.exponent setup.memory
  have incoming := current.move frame setup.memory
  have args : ProductOperands c site t d x y :=
    ⟨frame.work, setup.dest.trans dAddr, setup.left.trans xAddr, setup.right.trans yAddr, dx, dy⟩
  have word : (slotWords c.cpu t y).value = tableValue c factor := by simpa only [slotWords, setup.memory] using rhs
  have canon : @RightCanonical base c t y := by
    change (slotWords c.cpu t y).value < Crypto.BlsFpNeg.modulus
    rw [word]
    exact (Fp.powNat (inputFp c) factor).lt
  obtain ⟨_, path, after, res⟩ := product_stage_exact c site args canon frame pc (images.wrapper_run before)
  have carry := product_keeps_lanes c site args res
  exact ⟨(Native.ofWrapper before).append path,
    incoming.product small args after res word, product_return_pc c site res, carry.2.2.2.1.trans setup.index⟩

end Crypto.BlsFpPow.RISCV64.Standard
