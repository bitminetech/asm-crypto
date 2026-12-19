import Proofs.BlsPairingCheck.X86Computed
import Proofs.BlsMillerLoop.X86Serial

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.KzgBitReversal.X86_64 (move)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.X86_64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]
open Crypto.BlsMillerLoop.X86_64 (CanRead CanWrite)
open Crypto.BlsFp6Mul.X86_64 (Subset)

variable {start s t u : X86.Cpu} {auth : Authority} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : X86.Cpu} {rights : Authority}
open Crypto.BlsFp12CyclotomicPow.X86_64 (observations Grants)
open Crypto.KzgBitReversal.X86_64 (immediate)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observed)

variable {q : Probe} {j : Nat} {a : Word}
open Crypto.ARM64.Imported (caller_region_read)
open Crypto.BlsFp12CyclotomicPow.X86_64 (clear)
open Crypto.BlsMiller (Allows)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsMillerLoop (OneAccess)
open Crypto.ARM64.Imported (caller_region_write)
open Crypto.Poly1305.X86_64 (saveWord)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observed)
open Crypto.BlsFp12Mul (values)
open Crypto.BlsFp12CyclotomicPow (oneValue)

variable {xs : List Pair} {answer : Bool}
open Crypto.BlsMillerLoop.X86_64 (spill Restored)
open Crypto.HMACSHA256.ARM64 (writeWords_word read64_eq_of_cells)
open Crypto.HMACSHA256.X86_64 (savedBase)
open Crypto.BlsClearCofactor.X86_64 (ReturnReady)
open Crypto.BlsMillerLoop.X86_64 (RestoreReads)
open Crypto.X86_64 (savedReg)

structure ExitData (s : X86.Cpu) (auth : Authority) : Prop where
  incoming : (⟨s.regs.get .rsp,8⟩ : Region).Valid
  intact : ∀ p, (⟨s.regs.get .rsp,8⟩ : Region).Contains p → ¬written (buffers s) (stack s).full p
  readLink : Allows (CanRead auth) ⟨s.regs.get .rsp,8⟩
  target : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true

structure BeforeReturn (s : X86.Cpu)  (auth : Authority) (t : X86.Cpu) (xs : List Pair) : Prop where
  active : Active s auth (buffers s) t
  pos : t.rip = s.rip + 1557#64
  value : (memory t).read64 (buffers s).valid = if reference xs then 1 else 0
  outside : Preserves (buffers s) (stack s).full (memory s) (memory t)
  saved : Unchanged (Crypto.X86_64.byteView (spill s)) (memory t) (stack s).savedArea

def released (s : X86.Cpu) := execute release s
def releaseEvents (s : X86.Cpu) : Trace := observations release s

theorem release_checked : scalarCheck 1557 release = true := by
  cases ‹FeatureProfile› with | mk fast => cases fast <;> decide +kernel

omit [FeatureProfile] in
theorem release_size (s : X86.Cpu) : (releaseEvents s).length = 8 := rfl

theorem BeforeReturn.ready (a : ExitData s auth) (h : BeforeReturn s auth t xs) :
    ReturnReady s t := by
  refine ⟨h.active.top,h.active.live,a.target,?_,Stack.save_valid h.active.fits (by exact (by decide : 8 ≤ 56)),?_⟩
  · rw [Crypto.X86_64.byteView_read64,Crypto.X86_64.byteView_read64]
    apply read64_eq_of_cells
    intro j
    exact h.outside _ (a.intact _
      (caller_region_contains_offset _ a.incoming j.val j.isLt))
  · intro p hit
    have byte := read8_of_cell _ (h.saved p hit)
    rw [memory,BlsMillerLoop.X86_64.memory,Crypto.X86_64.byteView_read,Crypto.X86_64.byteView_read] at byte
    exact byte

theorem BeforeReturn.reads (a : ExitData s auth) (h : BeforeReturn s auth t xs) :
    RestoreReads t auth := by
  intro i hi
  have top : t.regs.get .rsp + 8#64 = savedBase s := by
    rw [h.active.top,savedBase]
    change s.regs.get .rsp - 56#64 + 8#64 = _
    rw [BitVec.sub_eq_add_neg,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (s.regs.get .rsp + ·) (by decide : -56#64 + 8#64 = -48#64)
  rw [top]
  by_cases low : i < 48
  · have own : (stack s).link ≤ (stack s).own := by exact (by decide : 8 ≤ 56)
    apply h.active.access.reads
    exact .inr (.inr (.inr (Stack.local_in h.active.fits _ (Stack.save_in h.active.fits own _
      (caller_region_contains_offset _ (Stack.save_valid h.active.fits own) i low)))))
  · have addr : savedBase s + BitVec.ofNat 64 i =
        s.regs.get .rsp + BitVec.ofNat 64 (i-48) := by
      rw [savedBase,show i = 48 + (i-48) by omega,BitVec.ofNat_add,← BitVec.add_assoc,
        Nat.add_sub_cancel_left]
      exact congrArg (· + BitVec.ofNat 64 (i-48)) (BitVec.sub_add_cancel _ _)
    rw [addr]
    exact a.readLink _ (caller_region_contains_offset _ a.incoming (i-48)
      (by change i-48 < 8;omega))

#print axioms release_checked
#print axioms release_size
#print axioms BeforeReturn.ready
#print axioms BeforeReturn.reads

end Crypto.BlsPairingCheck.X86_64
