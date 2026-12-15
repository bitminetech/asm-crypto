import Proofs.KzgBatchInverse.ARMUnit

namespace Crypto.Kzg.BatchInverse.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)



open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.FrInverse (encodeValue)


open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read caller_region_write)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead)

variable {c : Context} {s t : State}

def capture := initial ++ loadSize
def reserved (s : State) := runDecoded capture s

theorem capture_ok : checkStraightLine wrapper 0 capture = true := by
  decide +kernel

theorem Ready.saveArea (h : Ready c s) (p : Address) (hp : c.frame.savedArea.Contains p) :
    c.frame.area.Contains p :=
  h.layout.good.inside _ _ (by simp only [Context.frame,layoutAt,Stack.bytes]; decide) p hp

theorem Ready.stackAligned (h : Ready c c.entry) : c.entry.spAligned = true := by
  apply beq_iff_eq.mpr
  apply mask_of_aligned
  have eq := h.layout.stack
  change (c.entry.sp - 160#64).toNat % 16 = 0 at eq
  simp only [BitVec.toNat_sub,BitVec.toNat_ofNat] at eq
  omega

theorem Ready.frameAligned (h : Ready c c.entry) :
    (c.entry.sp - 96#64) &&& 15#64 = 0#64 := by
  apply mask_of_aligned
  have eq := h.layout.stack
  change (c.entry.sp - 160#64).toNat % 16 = 0 at eq
  simp only [BitVec.toNat_sub,BitVec.toNat_ofNat] at eq ⊢
  omega

theorem Ready.saveWrite (h : Ready c c.entry) (j : Fin 12) :
    c.entry.mem.canWrite (c.entry.sp - 96#64 + BitVec.ofNat 64 (8 * j.val)) 8 = true := by
  have w := caller_region_write _ _ (save_valid h.layout.good)
    (fun p hp => h.write p (.inl (h.saveArea p hp))) (8*j.val) 8 (by change 8*j.val+8 ≤ 96;omega)
  rw [h.layout.good.saved_eq] at w
  exact w

theorem Ready.countRead (h : Ready c c.entry) :
    (savedMemory c.entry).canRead (c.entry.readReg64 .x1) 8 = true := by
  have a := caller_region_read _ _ h.layout.valid.length (fun p hp => h.read p (.inl (.inr hp))) 0 8 le_rfl
  rw [show BitVec.ofNat 64 0 = 0#64 by rfl,BitVec.add_zero] at a
  exact writeWords_canRead _ _ _ _ _ _ a

end Crypto.Kzg.BatchInverse.ARM64
