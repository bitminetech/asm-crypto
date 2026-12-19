import Proofs.BlsPairingCheck.RISCVWalk
import Proofs.BlsPairingCheck.Unit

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

structure OneData (start : Crypto.RISCV64.CPU) (_sc : BorrowScope) (l : Layout) : Prop where
  pool : UnitPool l (stack start).full (memory start) (oneBase start.pc)
  reads : Allows (fun p => start.mem.canRead p 1 = true) (copiedRegion (oneBase start.pc) 6)

theorem Cursor.one_access {off : Nat} (h : Cursor start sc l off i n k s) (d : OneData start sc l) :
    UnitPool l (stack start).full (memory s) (oneBase start.pc) ∧
    OneAccess (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true) l.work (oneBase start.pc) 66 := by
  have p := d.pool.keep h.travel.kept
  exact ⟨p,p.access h.active.access (fun a hit => h.travel.reads a (d.reads a hit))⟩

def checkStart := compareOne.take 7
def checkEnd : List Op := [scalar (.branch .ne 5 0 30) 4]

set_option maxHeartbeats 18000000 in
theorem comparison_checked :
    checkFragment Image.riscvInstructions 322 checkStart = true ∧ checkFragment Image.riscvInstructions 344 compareWord = true ∧
    checkFragment Image.riscvInstructions 370 checkEnd = true := by
  decide +kernel

structure Comparing (l : Layout) (src : Word) (j : Nat) (s : Crypto.RISCV64.CPU) : Prop where
  left : s.reg 29 = word l.temp j
  right : s.reg 30 = word src j
  value : s.reg 5 = differences (memory s) l.temp src j
  count : s.reg 7 = BitVec.ofNat 64 (6-j)

#print axioms Cursor.one_access
#print axioms comparison_checked

end Crypto.BlsPairingCheck.RISCV64
