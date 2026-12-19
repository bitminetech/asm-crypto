import Proofs.BlsMillerLoop.ARMBeforeReturn

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)
open Arm64 (Instr)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.BlsFp12CyclotomicPow.ARM64 (pairCopy zeroPair)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (decodeAt)
open Crypto.ARM64.Imported (instructionObservation)
open Arm64 (ConditionHolds)
open Crypto.ARM64.Imported (InstructionObservation allPerm_true_iff)
open EthLib.Cryptography.Bls (Fp12)
variable {base : Word} {s t : Arm64.State} {es : List InstructionObservation} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}
variable {m n : Arm64.Memory} {site : Site} {v : BlsMillerLoop.State}
  {f : Fp12} {left right : List Row} {r : Row} {add : Bool}
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.HMACSHA256.ARM64 (saveCode frameMem enteredState enter_code savedRegister restoreCode)

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (writeWords_word read64_eq_of_cells)

def released (s : Arm64.State) := runDecoded (restoreCode 96#64) s
def releaseEvents (s : Arm64.State) := decodedEvents (restoreCode 96#64) s

theorem release_checked : checkStraightLine program 628 (restoreCode 96#64) = true := by
  decide +kernel

theorem release_size (s : Arm64.State) : (releaseEvents s).length = 7 := rfl

theorem BeforeReturn.word (h : BeforeReturn base s t xs) (i : Fin 12) :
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

open Crypto.HMACSHA256.ARM64 (return_code restoreState restored_register restore_code_events frameReturnEvents)

theorem BeforeReturn.aligned (a : Entry base s) (h : BeforeReturn base s t xs) :
    t.spAligned = true := by
  simp [Arm64.State.spAligned,h.active.top,Stack.body,stack,a.stackAligned]

theorem BeforeReturn.events (a : Entry base s) (h : BeforeReturn base s t xs) :
    releaseEvents t = frameReturnEvents t.pc t.sp 96#64 (s.readReg64 .lr) := by
  have link : t.mem.read64 (t.sp + 8#64) = s.readReg64 .lr := h.word 1
  rw [releaseEvents,restore_code_events _ _ (h.aligned a) (release_grants h.active),link]

#print axioms release_checked
#print axioms release_size
#print axioms BeforeReturn.word
#print axioms BeforeReturn.aligned
#print axioms BeforeReturn.events

end Crypto.BlsMillerLoop.ARM64
