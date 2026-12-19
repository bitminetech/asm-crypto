import Proofs.BlsPairingCheck.ARMInstall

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

theorem Begin.can (h : Begin s) :
    (pushed s).mem.canRead (buffers s).pairs 8 = true := by
  have can : s.mem.canRead (buffers s).pairs 8 = true := by
    simpa [Layout.header] using caller_region_read _ _ h.access.frame.header
      (fun q hit => h.access.reads q (.inl ((buffers s).header_in q hit))) 0 8 (by change 0+8 ≤ 8;decide)
  rw [h.push.mem]
  exact Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ 12 _ _ can

def captured (s : Arm64.State) := installed (pushed s)
def captureEvents (s : Arm64.State) : Trace := decodedEvents capture s

theorem capture_size (s : Arm64.State) : (captureEvents s).length = 13 := rfl

theorem Begin.installed (h : Begin s) :
    let t := captured s
    Preserved (pushed s) t ∧ t.pc = s.pc + 52#64 ∧
    memory t = memory (pushed s) ∧ Pointers (buffers s) 0 (buffers s).count 0 t := by
  obtain ⟨pairs,work,out⟩ := pushed_args h.push
  obtain ⟨fixed,pc,mem,ptrs⟩ := install_effect (l := buffers s) pairs work out
    (pushed_count h.push h.fits h.access.frame) h.can
  refine ⟨fixed,?_,mem,ptrs⟩
  rw [captured,pc,h.push.pc,BitVec.add_assoc]
  rfl

#print axioms Begin.can
#print axioms capture_size
#print axioms Begin.installed

end Crypto.BlsPairingCheck.ARM64
