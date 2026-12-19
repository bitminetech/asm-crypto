import Proofs.BlsPairingCheck.RISCVCapture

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

theorem capture_shape (s : CPU) : runDecoded capture s = captured s := by
  change runDecoded (enter ++ install) s = runDecoded install (pushed s)
  rw [runDecoded,List.foldl_append]
  have first : runDecoded enter s = pushed s := by
    simp only [enter,runDecoded,pushed,BlsMillerLoop.RISCV64.enter,
      BlsFp12CyclotomicPow.RISCV64.execute,List.foldl_cons,List.foldl_nil,scalar_step,
      BlsFp12CyclotomicPow.RISCV64.scalar_step]
  exact congrArg (runDecoded install) first

theorem Begin.capture (e : Begin s sc) :
    Path s sc s (captureEvents s) (captured s) ∧
    Cursor s sc (buffers s) 44 0 (buffers s).count 0 (captured s) := by
  obtain ⟨fixed,pc,same,ptrs⟩ := e.installed
  have keep : Keeps (buffers s) (stack s).full (memory s) (memory (captured s)) := by
    rw [same]
    exact Pushed.keep e.push e.fits
  have run : Path s sc s (captureEvents s) (captured s) :=
    by
      rw [← capture_shape]
      exact fragment_exact e.placed e.perm capture_checked (by simp) e.grants
  exact ⟨run,⟨⟨e.access.frame,fun p hit => run.read p (e.access.reads p hit),
    fun p hit => run.write p (e.access.writes p hit)⟩,e.placed.keep e.code run.permissions keep,
    e.fits,fixed.stack.trans e.push.top,e.stackAligned,e.code,e.perm.preserved run.permissions,e.links⟩,
    ⟨keep,fun p => run.read p⟩,pc,ptrs,run.permissions⟩

theorem Begin.before (e : Begin s sc) (body : Computed s sc (buffers s) (reference xs) (captured s) es t) :
    BeforeReturn s sc t xs := by
  have own : (stack s).link ≤ (stack s).own := by exact (by decide : 0 ≤ 112)
  have top := e.installed.1.trans body.fixed
  refine ⟨body.active,body.pc,body.value,?_,?_,top.gp.trans e.push.s3,top.tp.trans e.push.s4⟩
  · intro p no
    exact (body.outside p no).trans (e.capture.2.travel.kept p (fun hit => no (.inr hit)))
  · have saved := body.saved
    rw [e.installed.2.2.1,memory,BlsMillerLoop.RISCV64.memory,e.push.mem] at saved
    exact fun p hit => saved p (Stack.save_in e.fits own p hit)

#print axioms capture_shape
#print axioms Begin.capture
#print axioms Begin.before

end Crypto.BlsPairingCheck.RISCV64
