import Proofs.BlsPairingCheck.RISCVIssue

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

theorem issued_limit (s : Crypto.RISCV64.CPU) : (issued s).length ≤ 3 :=
  (by decide : 2 ≤ 3)

theorem Cursor.issued_public (h : Related start other) (a : Cursor start sc l 400 i n k s) (b : Cursor other rc l 400 i n k t) :
    issued s = issued t := by
  obtain ⟨pc,sp⟩ := Cursor.common h a b
  have r := a.ptrs.output
  have m := b.ptrs.output
  have shape (z : CPU) : issued z =
      nativeEvents [[.fetch z.pc 4],[.fetch (z.pc + 4#64) 4,.write (z.reg 19) .double]] := by
    have store (w : CPU) : (scalar (.store .double 5 19 0) 4).accesses w =
        [.fetch w.pc 4,.write (w.reg 19 + 0#64) .double] := rfl
    have flag (w : CPU) : (Op.setIfZero 5 5).accesses w = [.fetch w.pc 4] := rfl
    simp only [store,flag,issued,publish,observations,Op.step,CPU.advance,CPU.put]
    simp (config := {decide := true}) [CPU.reg]
  rw [shape,shape,pc,r,m]

#print axioms issued_limit
#print axioms Cursor.issued_public

end Crypto.BlsPairingCheck.RISCV64
