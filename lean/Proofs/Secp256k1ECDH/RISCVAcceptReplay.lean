import Proofs.Secp256k1PointMul.RISCVNative
import Proofs.Secp256k1ECDH.RISCVSerializeGrants

namespace Crypto.Secp256k1.ECDH.RISCV64
open Crypto.Secp256k1.PublicKey (valid encode)

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay fragment_replay)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside stackRegion)
open Crypto.HMACSHA256.ARM64 (writeWords_word)
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlots)
open Crypto.Poly1305.RISCV64 (frameSlotAddress savedOffset)
open Crypto.P256.PointLoad (read_word_on)
open Crypto.Secp256k1.PointAdd.RISCV64 (read64_granted)
open Crypto.X25519.Invert.RISCV64 (execute observations DataGrants)
open Crypto.Secp256k1.PointMul.RISCV64 (restoreCode restore_effect restore_grants)

set_option maxRecDepth 21000
set_option maxHeartbeats 1800000

structure Accepted (s t : CPU) (xy : Nat × Nat) : Prop where
  pc : t.pc = s.reg 1#5
  stack : t.reg 2#5 = s.reg 2#5
  status : t.reg 10#5 = 0#64
  savedRegs : ∀ i : Fin 13, t.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  bytes : ∀ i : Fin 33, t.mem.read8 (s.reg 12#5 + BitVec.ofNat 64 i.val) = ((encode xy).get i).toBitVec
  outside : ∀ p, ¬(frame s).Contains p → ¬(output s).Contains p → t.mem.cells p = s.mem.cells p

def returnSuccess (s : CPU) := execute restoreCode (serialized s)

theorem accepted_return {base : Addr} {s t : CPU} {xy : Nat × Nat}
    [Prefix s] (c : Invocation base s) (ready : AffineReady base s t xy) :
    Accepted s (returnSuccess t) xy := by
  have serial := serialize_result c ready
  have spillFit : 1280 + 104 ≤ (frame s).bytes := by change 1384 ≤ 1392; decide
  have spillValid : (PointMul.RISCV64.saved s).Valid := by
    rw [saved_slice]
    exact regionSlice_valid _ _ _ c.memoryRead.valid spillFit
  have stable (q : Addr) (inside : (PointMul.RISCV64.saved s).Contains q) :
      (serialized t).mem.cells q = (saved s).mem.cells q :=
    (serialized_outside c ready q (fun hit => c.frameOutput q ⟨regionSlice_inside _ _ _ c.memoryRead.valid
      spillFit _ (saved_slice s ▸ inside), hit⟩)).trans (ready.spills q inside)
  have word (i : Fin 13) :
      (serialized t).mem.read64 ((PointMul.RISCV64.saved s).base + BitVec.ofNat 64 (8 * i.val)) =
        s.reg (frameSlot i.val).register := by
    have fits : 8 * i.val + 8 ≤ (PointMul.RISCV64.saved s).bytes := by
      change 8 * i.val + 8 ≤ 104
      have := i.isLt
      omega
    rw [read_word_on spillValid stable _ fits, (save_effect s).memory]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  have epilogue := restore_effect s (serialized t) serial.stack c.returnAligned word
  have passed : (returnSuccess t).reg 10#5 = (serialized t).reg 10#5 :=
    keeps_register restoreCode (serialized t) 10 (by decide +kernel)
  have mem : (returnSuccess t).mem = (serialized t).mem := epilogue.memory
  refine ⟨epilogue.returns, epilogue.stack, passed.trans serial.status, epilogue.saved, ?_, ?_⟩
  · rw [mem]
    exact serial.bytes
  · intro p frameAway outputAway
    rw [mem, serialized_outside c ready p outputAway]
    exact ready.outside p frameAway

theorem accepted_restore_replay {base : Addr} {s t : CPU} {xy : Nat × Nat} {events : List (List Access)}
    [Prefix s] (c : Invocation base s) (ready : AffineReady base s t xy)
    (front : Replay (imagesAt base) s events (serialized t)) :
    Replay (imagesAt base) (serialized t) (observations restoreCode (serialized t)) (returnSuccess t) := by
  have serial := serialize_result c ready
  have stack : (serialized t).reg 2#5 = s.reg 2#5 - 400#64 := serial.stack
  have grants : DataGrants restoreCode (serialized t) := by
    apply restore_grants
    intro slot inside
    have inRange : ∀ slot ∈ frameSlots, slot.index < 13 := by decide +kernel
    have bound := inRange slot inside
    have address : frameSlotAddress 288 (serialized t) slot =
        (frame s).base + BitVec.ofNat 64 (1280 + 8 * slot.index) := by
      unfold frameSlotAddress savedOffset frame stackRegion
      rw [stack]
      simp only [BitVec.ofNat_add]
      bv_omega
    rw [address]
    exact front.keeps_access _ (read64_granted s.mem (frame s) c.memoryRead c.frame_aligned _ (by omega) (by
      change 1280 + 8 * slot.index + 8 ≤ 1392
      omega))
  change Replay (imagesAt base) (serialized t) _ (execute restoreCode (serialized t))
  exact fragment_replay (return_checked base) serial.pc (front.keeps_code c.loaded)
    (front.keeps_exec (c.executable .main)) grants

def acceptedPair (s : CPU) [Prefix s] : Nat × Nat :=
  let q := PointMul.reference (inputValue s) (peerPoint s)
  PointAffine.reference ⟨q.x, q.y, q.z⟩

def acceptedBound := PointMul.RISCV64.instructionBound + PointAffine.RISCV64.stepBound + LiftX.RISCV64.stepBound + 360

theorem accepted_replay {base : Addr} {s : CPU} [Prefix s] (c : Invocation base s)
    (yes : valid (inputValue s) = true)
    (fetchPadding : ∀ r : PointAffine.RISCV64.PowerImage,
      s.mem.canExec (codeRegion base (.affine (.leaf r))).base (codeRegion base (.affine (.leaf r))).bytes = true) :
    ∃ t events, Replay (imagesAt base) s events t ∧ Accepted s t (acceptedPair s) ∧ events.length ≤ acceptedBound := by
  obtain ⟨m, em, mul, mResult, mBound⟩ := run_mul c yes
  have throughMul := (mul_path c yes).append mul
  obtain ⟨affine, ea, aff, ready, aBound⟩ := run_affine c yes throughMul mResult fetchPadding
  have readyResult : AffineReady base s affine (acceptedPair s) := ready
  have throughAffine := throughMul.append aff
  have written := throughAffine.append (serialize_replay c readyResult throughAffine)
  have whole := written.append (accepted_restore_replay c readyResult written)
  refine ⟨_, _, whole, accepted_return c readyResult, ?_⟩
  simp only [List.length_append, PointMul.RISCV64.observations_length]
  have localLen : gate.length + setupMul.length + (mulArguments ++ [callMul]).length +
      (affineArguments ++ [callAffine]).length + successCode.length + restoreCode.length ≤ 200 := by decide +kernel
  simp only [List.length_append] at localLen

  have := c.count
  unfold acceptedBound
  omega

#print axioms accepted_replay

end Crypto.Secp256k1.ECDH.RISCV64
