import Proofs.KzgVerifyBlobKzgProofBatch.ARMRowSource
import Proofs.KzgVerifyBlobKzgProofBatch.ARMCallerColumns

set_option autoImplicit false
set_option maxRecDepth 70000
set_option maxHeartbeats 24000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsExpandMessageXmd.ARM64 (observations load)
open Crypto.Poly1305.ARM64 (checkStraightLine fragment_replay routineImage)
open Calls (program)


structure Preserves (s u : State) : Prop where
  cfg : u.readReg64 .x19 = s.readReg64 .x19
  blobs : u.readReg64 .x20 = s.readReg64 .x20
  keys : u.readReg64 .x21 = s.readReg64 .x21
  proofs : u.readReg64 .x22 = s.readReg64 .x22
  scratch : u.readReg64 .x23 = s.readReg64 .x23
  out : u.readReg64 .x24 = s.readReg64 .x24
  count : u.readReg64 .x25 = s.readReg64 .x25
  index : u.readReg64 .x26 = s.readReg64 .x26

theorem Preserves.trans {s u t : State} (one : Preserves s u) (two : Preserves u t) :
    Preserves s t :=
  ⟨two.cfg.trans one.cfg,
    two.blobs.trans one.blobs,
    two.keys.trans one.keys,
    two.proofs.trans one.proofs,
    two.scratch.trans one.scratch,
    two.out.trans one.out,
    two.count.trans one.count,
    two.index.trans one.index⟩

theorem Preserves.saved {s u : State}
    (h : ∀ i : Fin 12, u.readReg64 (Crypto.HMACSHA256.ARM64.savedRegister i.val) =
      s.readReg64 (Crypto.HMACSHA256.ARM64.savedRegister i.val)) :
    Preserves s u :=
  ⟨h 2,
    h 3,
    h 4,
    h 5,
    h 6,
    h 7,
    h 8,
    h 9⟩

theorem Preserves.stable {s u : State}
    (h : nonvolatile u = nonvolatile s) :
    Preserves s u :=
  ⟨congrFun h 1,
    congrFun h 2,
    congrFun h 3,
    congrFun h 4,
    congrFun h 5,
    congrFun h 6,
    congrFun h 7,
    congrFun h 8⟩

theorem Preserves.next (check : Check) (base : BitVec 64) (s : State) :
    Preserves s (Reject.next check base s) := by
  cases check <;> constructor <;> rfl

#print axioms Preserves.trans
#print axioms Preserves.saved
#print axioms Preserves.stable
#print axioms Preserves.next
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64
