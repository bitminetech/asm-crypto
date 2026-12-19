import Proofs.BlsPairingCheck.RISCVEnter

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
open Crypto.BlsMiller (Allows)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsMillerLoop (OneAccess)
open Crypto.ARM64.Imported (caller_region_write)
open Crypto.BlsFp12Mul (values)
open Crypto.BlsFp12CyclotomicPow (oneValue)

variable {xs : List Pair} {answer : Bool}
open Crypto.BlsMillerLoop.RISCV64 (spill Restored)
open Crypto.HMACSHA256.ARM64 (writeWords_word read64_eq_of_cells)
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlots)
open Crypto.BlsMillerLoop.RISCV64 (Reads)
open Crypto.BlsMillerLoop.RISCV64 (Pushed push_effect pushed)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.BlsMillerLoop.RISCV64 (Writes)

open Crypto.AES128CTR.RISCV64 (observations_append data_grants_append)


theorem Begin.capture_public (h : Related start other) (_a : Begin start sc) (_b : Begin other rc)
    (eq : buffers start = buffers other) : captureEvents start = captureEvents other := by
  have pc := h.pc
  have sp : start.reg 2 = other.reg 2 := by
    exact congrArg Stack.sp h.stack
  have top : start.regs[2] = other.regs[2] := sp
  have arg : start.regs[10] = other.regs[10] := congrArg Layout.pairs eq
  simp (config := {decide := true}) [captureEvents,RISCV64.capture,enter,observations,Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,Op.step,scalar,
    Crypto.Poly1305.RISCV64.scalar,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.put,CPU.advance,CPU.write,CPU.reg,pc,top,arg]

#print axioms Begin.capture_public

end Crypto.BlsPairingCheck.RISCV64
