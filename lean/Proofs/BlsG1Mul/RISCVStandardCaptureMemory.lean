import Proofs.BlsG1Mul.RISCVStandardSavedArea
import Proofs.BlsG1Mul.RISCVStandardPrologueGrants

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU Access)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.ARM64.Imported (caller_outside_delta)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem capture_outside (s : CPU) (valid : (savedArea s).Valid)
    (memory : (captured s).mem = writeWords s.mem (s.reg 2#5-112#64)
      (fun i => s.reg (frameSlot i).register) 13)
    (addr : BitVec 64) (away : ¬(savedArea s).Contains addr) :
    (captured s).mem.cells addr = s.mem.cells addr := by
  rw [memory]
  exact writeWords_outside _ _ _ 13 addr (by
    have h := caller_outside_delta _ valid _ away
    change 112 ≤ (addr - (s.reg 2#5 - 112#64)).toNat at h
    omega)

theorem capture_saved (s : CPU)
    (memory : (captured s).mem = writeWords s.mem (s.reg 2#5-112#64)
      (fun i => s.reg (frameSlot i).register) 13) :
    ∀ addr, (savedArea s).Contains addr →
      (captured s).mem.cells addr =
        (writeWords s.mem (s.reg 2#5-112#64) (fun i => s.reg (frameSlot i).register) 13).cells addr := by
  intro addr _
  rw [memory]

#print axioms capture_outside
end Crypto.BlsG1Mul.Standard.RISCV64
