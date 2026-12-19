import Proofs.BlsPairingCheck.X86Capture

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
open Crypto.BlsMillerLoop.X86_64 (Pushed push_effect pushed)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.Poly1305.X86_64 (callerEnter loadWord)
open Crypto.HMACSHA256.X86_64 (frame_saved_memory frame_saved_outside)
open Crypto.X86_64 (byteView)

open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observations_append)

theorem Begin.capture (e : Begin s auth) :
    Path s auth s (captureEvents s) (captured s) ∧
    Cursor s auth (buffers s) 33 0 (buffers s).count 0 (captured s) := by
  obtain ⟨fixed,pc,same,ptrs⟩ := e.installed
  have keep : Keeps (buffers s) (stack s).full (memory s) (memory (captured s)) := by
    rw [same]
    exact Pushed.keep e.push e.fits
  have live := fixed.live.trans e.push.live
  have run := scalar_observations capture_checked (start := s) (s := s) (by simp) e.grants live e.placed
  exact ⟨.wrapper run,⟨e.access,LinkedReplay.placed run e.placed,e.fits,fixed.stack.trans e.push.top,
    e.stackAligned,e.code,live,e.targets,e.links⟩,⟨keep⟩,pc,ptrs⟩

theorem Begin.before (e : Begin s auth) (body : Computed s auth (buffers s) (reference xs) (captured s) es t) :
    BeforeReturn s auth t xs := by
  have own : (stack s).link ≤ (stack s).own := by exact (by decide : 8 ≤ 56)
  refine ⟨body.active,body.pc,body.value,?_,?_⟩
  · intro p no
    exact (body.outside p no).trans (e.capture.2.travel.kept p (fun hit => no (.inr hit)))
  · have saved := body.saved
    rw [e.installed.2.2.1,memory,BlsMillerLoop.X86_64.memory,e.push.mem] at saved
    exact fun p hit => saved p (Stack.save_in e.fits own p hit)

#print axioms Begin.capture
#print axioms Begin.before

end Crypto.BlsPairingCheck.X86_64
