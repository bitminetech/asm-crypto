import Proofs.BlsPairingCheck.RISCVSetup
import Proofs.BlsPairingCheck.Impact
import Proofs.BlsMillerLoop.RISCVActive
import Proofs.BlsPairingCheck.RISCVPermissions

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
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell allPerm_true_iff)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions allPerm_eq_of_perm)

variable {start s t u : Crypto.RISCV64.CPU} {sc : BorrowScope} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}

def CodeFixed (l : Layout) (start : Crypto.RISCV64.CPU) : Prop :=
  ∀ (piece : Piece) (i : Nat), i < byteLength piece.bytes →
    ¬written l (stack start).full (piece.addr start + BitVec.ofNat 64 i)

theorem Placed.keep (h : Placed start s) (code : CodeFixed l start)
    (perm : ∀ p, t.mem.perm p = s.mem.perm p)
    (same : Keeps l (stack start).full (memory s) (memory t)) : Placed start t := by
  refine ⟨?_,?_,h.even⟩
  · intro piece j hj
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (same _ (fun y => code piece j hj (.inr y))))).trans
      (h.image piece j hj)
  · intro piece
    simp only [Arm64.Memory.canExec,allPerm_eq_of_perm perm (·.x)]
    exact h.exec piece

structure Active (start : Crypto.RISCV64.CPU) (sc : BorrowScope) (l : Layout) (s : Crypto.RISCV64.CPU) : Prop where
  access : BlsPairingCheck.Access l (stack start).full (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true)
  placed : Placed start s
  fits : (stack start).fits
  top : s.reg 2 = (stack start).body
  stackAligned : (stack start).child.toNat % 16 = 0
  code : CodeFixed l start
  perm : ScopedPermissions sc s.mem
  links : ∀ site : Site, (site.linkValue start.pc).toNat % 2 = 0

theorem Active.advance (h : Active start sc l s) (path : Path start sc s es t)
    (p : Preserved s t) (same : Keeps l (stack start).full (memory s) (memory t)) :
    Active start sc l t :=
  ⟨⟨h.access.frame,fun q hit => path.read q (h.access.reads q hit),
    fun q hit => path.write q (h.access.writes q hit)⟩,
   h.placed.keep h.code path.permissions same,h.fits,p.stack.trans h.top,h.stackAligned,h.code,
   h.perm.preserved path.permissions,h.links⟩

#print axioms Placed.keep
#print axioms Active.advance

end Crypto.BlsPairingCheck.RISCV64
