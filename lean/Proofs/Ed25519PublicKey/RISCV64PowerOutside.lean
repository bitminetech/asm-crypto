import Proofs.Ed25519PublicKey.RISCV64PowerABI

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

theorem powerField_outside (s called : CPU) (square : Bool) (args : PowerArguments s called square)
    (even : (called.reg 1#5).toNat % 2 = 0) (p : Addr)
    (result : 32 ≤ (p - (s.reg 2#5 + 32#64)).toNat)
    (scratch : 64 ≤ (p - (s.reg 2#5 - 64#64)).toNat) :
    ((Crypto.Poly1305.RISCV64.execute FieldOperation.mul.program called).mem.cells p) = s.mem.cells p := by
  have outside : fieldOutside .mul called p := by
    unfold fieldOutside
    rw [args.accumulator, args.stack]
    exact ⟨result, fun _ => scratch⟩
  exact ((field_result .mul called even).memory p outside).trans
    (congrArg (fun m : Arm64.Memory => m.cells p) args.memory)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem powerIteration_outside (s : CPU) (inv : PowerRoundGeometry s) (p : Addr)
    (result : 32 ≤ (p - (s.reg 2#5 + 32#64)).toNat)
    (scratch : 64 ≤ (p - (s.reg 2#5 - 64#64)).toNat) :
    (powerIteration s).mem.cells p = s.mem.cells p := by
  have square : (powerSquared s).mem.cells p = s.mem.cells p := powerField_outside s (powerSquareEntry s) true (squareArgs s) inv.squareEven p result scratch
  have probe := exponentProbe_effect (powerSquared s)
  have stack : (powerProbeResult s).reg 2#5 = s.reg 2#5 :=
    probe.stack.trans (powerSquare_product s inv.squareEven).stack
  have probeMem : (powerProbeResult s).mem = (powerSquared s).mem := probe.memory
  have probed : (powerProbeResult s).mem.cells p = s.mem.cells p := by rw [probeMem, square]
  have advanced := exponentAdvance_effect (powerSelected s) inv.index inv.indexReg
  have latch : (powerIteration s).mem = (powerSelected s).mem := advanced.2.2.1
  rw [latch, powerSelected]
  by_cases bit : exponentBit (powerSquared s) = true
  · rw [if_pos bit]
    exact (powerField_outside (powerProbeResult s) (powerProductEntry (powerProbeResult s)) false
      (productArgs (powerProbeResult s)) (inv.productEven bit) p
      (by rw [stack]; exact result) (by rw [stack]; exact scratch)).trans probed
  · rw [if_neg bit]
    exact probed

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem powerLoop_outside (s : CPU) (n : Nat) (p : Addr)
    (inv : ∀ i < n, PowerRoundGeometry (powerLoop s i))
    (result : 32 ≤ (p - (s.reg 2#5 + 32#64)).toNat)
    (scratch : 64 ≤ (p - (s.reg 2#5 - 64#64)).toNat) :
    (powerLoop s n).mem.cells p = s.mem.cells p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have stack := powerLoop_stack s n (fun i hi => inv i (by omega))
    exact (powerIteration_outside (powerLoop s n) (inv n (by omega)) p
      (by rw [stack]; exact result) (by rw [stack]; exact scratch)).trans (ih (fun i hi => inv i (by omega)))

end Crypto.Ed25519.PublicKey.RISCV64
