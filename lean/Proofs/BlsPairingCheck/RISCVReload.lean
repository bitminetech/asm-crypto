import Proofs.BlsPairingCheck.RISCVComputed
import Proofs.BlsMillerLoop.RISCVSerial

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

structure ExitData (s : Crypto.RISCV64.CPU) : Prop where
  link : (s.reg 1).toNat % 2 = 0

structure BeforeReturn (s : Crypto.RISCV64.CPU)  (sc : BorrowScope) (t : Crypto.RISCV64.CPU) (xs : List Pair) : Prop where
  active : Active s sc (buffers s) t
  pos : t.pc = s.pc + 408#64
  value : (memory t).read64 (buffers s).valid = if reference xs then 1 else 0
  outside : Preserves (buffers s) (stack s).full (memory s) (memory t)
  saved : Unchanged (spill s) (memory t) (stack s).savedArea
  s3 : t.reg 3 = s.reg 3
  s4 : t.reg 4 = s.reg 4

def released (s : Crypto.RISCV64.CPU) := runDecoded release s
def releaseEvents (s : Crypto.RISCV64.CPU) : Trace := nativeEvents (observations release s)

theorem release_checked : checkFragment Image.riscvInstructions 408 release = true := by
  decide +kernel

theorem release_size (s : Crypto.RISCV64.CPU) : (releaseEvents s).length = 15 := rfl

theorem BeforeReturn.word (h : BeforeReturn s sc t xs) (i : Fin 13) :
    t.mem.read64 (t.reg 2 + BitVec.ofNat 64 (8 * i.val)) = s.reg (frameSlot i.val).register := by
  have valid := Stack.save_valid h.active.fits (by exact (by decide : 0 ≤ 112))
  rw [h.active.top]
  have eq : t.mem.read64 ((stack s).body + BitVec.ofNat 64 (8 * i.val)) =
      (spill s).read64 ((stack s).body + BitVec.ofNat 64 (8 * i.val)) := by
    refine read64_eq_of_cells _ ?_
    intro j
    apply h.saved
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact caller_region_contains_offset _ valid _ (by change 8 * i.val + j.val < 112;omega)
  exact eq.trans (writeWords_word _ _ _ 13 _ i.isLt (by decide))

theorem BeforeReturn.reads (h : BeforeReturn s sc t xs) : Reads t := by
  have a := h.active
  have k : (stack s).body.toNat % 16 = 0 := by
    simpa [Stack.child,stack,Stack.body] using a.stackAligned
  intro n hn fit
  rw [a.top]
  have r : t.mem.canRead ((stack s).body + BitVec.ofNat 64 n) 8 = true :=
    caller_region_read _ _ (Stack.local_valid a.fits)
      (fun p hit => a.access.reads p (.inr (.inr (.inr (Stack.local_in a.fits p hit))))) _ _ fit
  simp [Crypto.RISCV64.Access.permitted,Crypto.RISCV64.Width.bytes,r]
  omega

#print axioms release_checked
#print axioms release_size
#print axioms BeforeReturn.word
#print axioms BeforeReturn.reads

end Crypto.BlsPairingCheck.RISCV64
