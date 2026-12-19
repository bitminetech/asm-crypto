import Proofs.BlsPairingCheck.ARMCapture

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.ARM64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)

variable {start s t u : Arm64.State} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : Arm64.State}
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Arm64 (Instr)
open Crypto.ARM64.Imported (instructionObservation dataAccesses addWithCarry64_sub)
open Arm64

variable {q : Probe} {j : Nat} {a : Word}
open Crypto.ARM64.Imported (caller_region_read)
open Crypto.BlsMiller (Allows)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsMillerLoop (OneAccess)
open Crypto.ARM64.Imported (caller_region_write)
open Crypto.BlsFp12Mul (values)
open Crypto.BlsFp12CyclotomicPow (oneValue)

variable {xs : List Pair} {answer : Bool}
open Crypto.BlsMillerLoop.ARM64 (spill Restored)
open Crypto.HMACSHA256.ARM64 (writeWords_word read64_eq_of_cells)
open Crypto.HMACSHA256.ARM64 (savedRegister restoreCode frameReturnEvents restore_code_events)
open Crypto.ARM64.Imported (ModeledCPUABI nonvolatile)
open Crypto.HMACSHA256.ARM64 (return_code restoreState restored_register)
open Crypto.BlsMillerLoop.ARM64 (Pushed push_effect pushed)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (saveCode save_code_events)
open Crypto.BlsMillerLoop.ARM64 (Writes)

open Crypto.HMACSHA256.ARM64 (writeWords_canRead decodedEvents_append)

theorem Begin.capture (e : Begin s) :
    Path s.pc s (captureEvents s) (captured s) ∧
    Cursor s (buffers s) 52 0 (buffers s).count 0 (captured s) := by
  obtain ⟨fixed,pc,same,ptrs⟩ := e.installed
  have keep : Keeps (buffers s) (stack s).full (memory s) (memory (captured s)) := by
    rw [same]
    exact Pushed.keep e.push e.fits
  have live := (fixed.live.trans e.push.live).trans e.live
  have run : Path s.pc s (captureEvents s) (captured s) :=
    fragment_exact (e.placed .wrapper) capture_checked (by simp) live
  exact ⟨run,⟨⟨e.access.frame,fun p hit => keep_read run p 1 (e.access.reads p hit),
    fun p hit => keep_write run p 1 (e.access.writes p hit)⟩,fun j => run.keeps_code (e.placed j),
    e.fits,fixed.stack.trans e.push.top,e.stackAligned,live,e.links⟩,
    ⟨keep,fun p => keep_read run p 1⟩,pc,ptrs⟩

theorem Begin.before (e : Begin s) (body : Computed s (buffers s) (reference xs) (captured s) es t) :
    BeforeReturn s t xs := by
  have own : (stack s).link ≤ (stack s).own := by exact (by decide : 0 ≤ 96)
  have top := e.installed.1.trans body.fixed
  refine ⟨body.active,body.pc,body.value,?_,?_,top.x18.trans e.push.x18,top.vectors.trans e.push.vregs,top.fpsr.trans e.push.fpsr,top.thread.trans e.push.tpidrEl0⟩
  · intro p no
    exact (body.outside p no).trans (e.capture.2.travel.kept p (fun hit => no (.inr hit)))
  · have saved := body.saved
    rw [e.installed.2.2.1,memory,BlsMillerLoop.ARM64.memory,e.push.mem] at saved
    exact fun p hit => saved p (Stack.save_in e.fits own p hit)

#print axioms Begin.capture
#print axioms Begin.before

end Crypto.BlsPairingCheck.ARM64
