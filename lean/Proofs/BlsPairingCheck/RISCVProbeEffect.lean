import Proofs.BlsPairingCheck.RISCVProbeStart
import Proofs.BlsG2Double.RISCVLoopPath

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.RISCV64 (CPU Instruction)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.RISCV64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions allPerm_eq_of_perm)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)

variable {start s t u : Crypto.RISCV64.CPU} {sc : BorrowScope} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : Crypto.RISCV64.CPU} {rc : BorrowScope}
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations)
open Crypto.RISCV64 (Width)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)

variable {q : Probe} {j : Nat} {a : Word}
open Crypto.ARM64.Imported (caller_region_read)

structure ReadResult (l : Layout) (i n k : Nat) (s t : Crypto.RISCV64.CPU) : Prop where
  fixed : Preserved s t
  same : memory t = memory s
  ptrs : Pointers l i n k t
  pc : t.pc = if s.reg 7 = 1#64 then s.pc + 16#64 else s.pc
  addr : t.reg 29 = s.reg 29 + 8#64
  value : t.reg 5 = (s.reg 5 ||| (memory s).read64 (s.reg 29))
  count : t.reg 7 = s.reg 7 - 1#64

theorem test_effect (p : Pointers l i n k s) :
    ReadResult l i n k s (runDecoded testWord s) := by
  have step : BlsG1Double.RISCV64.TestStep s (runDecoded testWord s) :=
    BlsG1Double.RISCV64.test_cycle s
  have keep (r : Crypto.RISCV64.Reg) (h : testWord.all (fun op => decide (op.registerTarget ≠ some r)) = true) :
      (runDecoded testWord s).reg r = s.reg r :=
    Crypto.AES128CTR.RISCV64.run_keeps_register _ _ _ (fun op hit => of_decide_eq_true (List.all_eq_true.mp h op hit))
  refine ⟨⟨?_,?_,?_⟩,step.memory,⟨?_,?_,?_,?_,?_⟩,step.pc,step.cursor,step.accumulator,step.count⟩
  all_goals rw [keep _ (by decide +kernel)]
  all_goals first | exact p.work | exact p.output | exact p.remaining | exact p.current | exact p.count

#print axioms test_effect

end Crypto.BlsPairingCheck.RISCV64
