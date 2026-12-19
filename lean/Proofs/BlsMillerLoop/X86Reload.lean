import Proofs.BlsMillerLoop.X86BeforeReturn

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open X86
open Crypto.BlsFp12Conjugate.X86_64 (src dst)
open Crypto.ChaCha20.X86_64 (fromReg execute)
open Crypto.BlsFp12CyclotomicPow.X86_64 (clear)
open Crypto.BlsFp12CyclotomicPow.X86_64 (copyOneWord zeroWord observations Grants)
open Crypto.Baseline (Authority)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)

open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observed)
open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (read8_of_cell)

open EthLib.Cryptography.Bls (Fp12)
open Crypto.BlsFp6Mul.X86_64 (restrict)
variable {start : Cpu} {auth : Authority} {s t : X86.Cpu} {es : List Event} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}
variable {m n : Arm64.Memory} {site : Site} {v : BlsMillerLoop.State}
  {f : Fp12} {left right : List Row} {r : Row} {add : Bool}
open Crypto.KzgBitReversal.X86_64 (move)
open Crypto.Poly1305.X86_64 (saveWord)
open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside)
open Crypto.X86_64 (byteView_write64)
open Crypto.Poly1305.X86_64 (callerEnter callerStack enteredCaller caller_enter_execution entered_caller_state)
open Crypto.HMACSHA256.X86_64 (pushedMemory savedBase)

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (writeWords_word read64_eq_of_cells)

def released (s : X86.Cpu) := execute release s
def releaseEvents (s : X86.Cpu) := observations release s

theorem release_checked : scalarCheck 1285 release = true := by
  decide +kernel

theorem release_size (s : X86.Cpu) : (releaseEvents s).length = 8 := rfl

open BlsClearCofactor.X86_64 (ReturnReady)
variable [FeatureProfile]

theorem BeforeReturn.ready (a : Entry s auth) (h : BeforeReturn s auth t xs) :
    ReturnReady s t := by
  refine ⟨h.active.top,h.active.live,a.target,?_,Stack.save_valid a.fits (by exact (by decide : 8 ≤ 56)),?_⟩
  · rw [Crypto.X86_64.byteView_read64,Crypto.X86_64.byteView_read64]
    apply read64_eq_of_cells
    intro j
    exact a.incoming.stable h.outside _
      (caller_region_contains_offset _ a.incoming.valid j.val j.isLt)
  · intro p hit
    have byte := read8_of_cell _ (h.saved p hit)
    rw [memory,Crypto.X86_64.byteView_read,Crypto.X86_64.byteView_read] at byte
    exact byte

theorem BeforeReturn.reads (a : Entry s auth) (h : BeforeReturn s auth t xs) :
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
    exact .inr (.inr (.inr (Stack.local_in a.fits _ (Stack.save_in a.fits own _
      (caller_region_contains_offset _ (Stack.save_valid a.fits own) i low)))))
  · have addr : savedBase s + BitVec.ofNat 64 i =
        s.regs.get .rsp + BitVec.ofNat 64 (i-48) := by
      rw [savedBase,show i = 48 + (i-48) by omega,BitVec.ofNat_add,← BitVec.add_assoc,
        Nat.add_sub_cancel_left]
      exact congrArg (· + BitVec.ofNat 64 (i-48)) (BitVec.sub_add_cancel _ _)
    rw [addr]
    exact a.readLink _ (caller_region_contains_offset _ a.incoming.valid (i-48)
      (by change i-48 < 8;omega))

#print axioms release_checked
#print axioms release_size
#print axioms BeforeReturn.ready
#print axioms BeforeReturn.reads

end Crypto.BlsMillerLoop.X86_64
