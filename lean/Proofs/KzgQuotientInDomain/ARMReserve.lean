import Proofs.KzgQuotientInDomain.ARMFinish
namespace Crypto.Kzg.QuotientInDomain.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack Outside)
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

theorem Ready.stackAligned (h : Ready c c.entry) : c.entry.spAligned = true := by
  apply beq_iff_eq.mpr
  apply BatchInverse.ARM64.mask_of_aligned
  have eq := h.layout.stack
  change (c.entry.sp - 160#64).toNat % 16 = 0 at eq
  simp only [BitVec.toNat_sub,BitVec.toNat_ofNat] at eq
  omega

theorem Ready.frameAligned (h : Ready c c.entry) :
    (c.entry.sp - 96#64) &&& 15#64 = 0#64 := by
  apply BatchInverse.ARM64.mask_of_aligned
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


def reserved (s : State) := runDecoded setup s
def entryEvents (s : State) := decodedEvents setup s
def Live (s : State) := s.status = .Running

theorem Ready.reserve (h : Ready c c.entry) (alive : Live c.entry) :
    c.Path c.entry (entryEvents c.entry) (reserved c.entry) ∧
    Initialized c.entry (reserved c.entry) ∧ Active c (reserved c.entry) ∧
    Outside c.frame.area (view c.entry) (view (reserved c.entry)) := by
  have e := initial_effect c.entry h.stackAligned h.frameAligned h.saveWrite
  have p : c.Path c.entry (entryEvents c.entry) (reserved c.entry) :=
    segment fragments.setupOK (by simp [Context.base]) h.code (e.live.trans alive)
  have good := h.layout.good
  have away : Outside c.frame.area (view c.entry) (view (reserved c.entry)) := by
    unfold view reserved
    rw [e.memory]
    intro q hq
    apply BatchInverse.ARM64.saved_frame _ (subframe good)
    intro hit
    apply hq
    apply h.saveArea
    rw [(subframe good).saved_eq] at hit
    rw [good.saved_eq]
    exact hit
  refine ⟨p,e,⟨h.next p (fun q hq _ => away q hq),?_⟩,away⟩
  intro q _
  unfold reserved
  rw [e.memory]
  rfl

end Crypto.Kzg.QuotientInDomain.ARM64
