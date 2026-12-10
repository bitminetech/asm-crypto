import Proofs.BlsFpPow.RISCVStandardCapturePath
import Proofs.BlsFpPow.RISCVStandardProductInputs

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.BlsFpPow.RISCV64 (Op execute copyLoop)

open Crypto.RISCV64 (Addr CPU)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256 (regionSlice_inside regionSlice_valid)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)

theorem Serial.keeps_read {base : Addr} {s t : CPU} {events : List (List Crypto.RISCV64.Access)}
    (run : Serial base s events t) (address : Addr) (size : Nat) (allowed : s.mem.canRead address size = true) :
    t.mem.canRead address size = true := by
  induction run with
  | nil => exact allowed
  | @step before out op off tail _ _ _ _ _ _ ih => exact ih (Op.keeps_read op before address size allowed)

private theorem save_area_addr (s : CPU) : (saveArea s).base = savedBase s := by
  change s.reg 2#5 - 1008#64 + 896#64 = s.reg 2#5 - 112#64
  bv_omega

theorem from_captured {base : Addr} (c : Invocation base) {s : CPU} {events : List (List Crypto.RISCV64.Access)}
    (run : Serial base c.cpu events s) (captured : Captured c.cpu s) : Working c s := by
  refine ⟨captured.stack, run.keeps_permission, run.keeps_read, ?_⟩
  intro p outside
  have inside (h : (saveArea c.cpu).Contains p) : (fullStack c.cpu).Contains p :=
    regionSlice_inside _ _ _ c.stack_valid (by change 896 + 112 ≤ 1008; decide) p h
  have valid : (saveArea c.cpu).Valid := regionSlice_valid _ _ _ c.stack_valid (by change 896 + 112 ≤ 1008; decide)
  have off := caller_outside_delta (saveArea c.cpu) valid p (fun h => outside (inside h))
  rw [save_area_addr] at off
  rw [captured.memory]
  apply writeWords_outside
  change 8 * 13 ≤ (p - savedBase c.cpu).toNat
  change 112 ≤ (p - savedBase c.cpu).toNat at off
  omega

end Crypto.BlsFpPow.RISCV64.Standard
