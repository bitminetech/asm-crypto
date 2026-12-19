import Proofs.BlsPairingCheck.ARMComputed
import Proofs.BlsMillerLoop.ARMSerial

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

structure ExitData (s : Arm64.State) : Prop where
  link : (s.readReg64 .lr).toNat % 4 = 0

structure BeforeReturn (s : Arm64.State) (t : Arm64.State) (xs : List Pair) : Prop where
  active : Active s (buffers s) t
  pos : t.pc = s.pc + 1056#64
  value : (memory t).read64 (buffers s).valid = if reference xs then 1 else 0
  outside : Preserves (buffers s) (stack s).full (memory s) (memory t)
  saved : Unchanged (spill s) (memory t) (stack s).savedArea
  x18 : t.readReg64 (.gpr 18) = s.readReg64 (.gpr 18)
  vregs : t.vregs = s.vregs
  fpsr : t.fpsr = s.fpsr
  tpidrEl0 : t.tpidrEl0 = s.tpidrEl0


def released (s : Arm64.State) := runDecoded (restoreCode 96#64) s
def releaseEvents (s : Arm64.State) : Trace := decodedEvents (restoreCode 96#64) s

theorem release_checked : checkStraightLine program 1056 (restoreCode 96#64) = true := by
  decide +kernel

theorem release_size (s : Arm64.State) : (releaseEvents s).length = 7 := rfl

theorem BeforeReturn.word (h : BeforeReturn s t xs) (i : Fin 12) :
    t.mem.read64 (t.sp + BitVec.ofNat 64 (8 * i.val)) = s.readReg64 (savedRegister i.val) := by
  have valid := Stack.save_valid h.active.fits (by exact (by decide : 0 ≤ 96))
  rw [h.active.top]
  have eq : t.mem.read64 ((stack s).body + BitVec.ofNat 64 (8 * i.val)) =
      (spill s).read64 ((stack s).body + BitVec.ofNat 64 (8 * i.val)) := by
    refine read64_eq_of_cells _ ?_
    intro j
    apply h.saved
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact caller_region_contains_offset _ valid _ (by change 8 * i.val + j.val < 96;omega)
  exact eq.trans (writeWords_word _ _ _ 12 _ i.isLt (by decide))

theorem BeforeReturn.reads (h : BeforeReturn s t xs) : BlsMillerLoop.ARM64.Reads t := by
  intro i
  rw [h.active.top]
  exact BlsMiller.word_reads (m := t.mem) (n := 12) (Stack.local_valid h.active.fits)
    (fun p hit => h.active.access.reads p (.inr (.inr (.inr (Stack.local_in h.active.fits p hit)))))
    (Nat.le_refl 96) i

theorem BeforeReturn.aligned (h : BeforeReturn s t xs) : t.spAligned = true := by
  have sa : (s.sp - 96#64).toNat % 16 = 0 := by
    simpa [Stack.child,Stack.body,stack] using h.active.stackAligned
  have eq : (s.sp - 96#64) &&& 15#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change (s.sp - 96#64).toNat &&& (2^4 - 1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact sa
  simp [Arm64.State.spAligned,h.active.top,Stack.body,stack,eq]

theorem BeforeReturn.events (h : BeforeReturn s t xs) :
    releaseEvents t = frameReturnEvents t.pc t.sp 96#64 (s.readReg64 .lr) := by
  have link : t.mem.read64 (t.sp + 8#64) = s.readReg64 .lr := h.word 1
  rw [releaseEvents,restore_code_events _ _ h.aligned h.reads,link]

#print axioms release_checked
#print axioms release_size
#print axioms BeforeReturn.word
#print axioms BeforeReturn.reads
#print axioms BeforeReturn.aligned
#print axioms BeforeReturn.events

end Crypto.BlsPairingCheck.ARM64
