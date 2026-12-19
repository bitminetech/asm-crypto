import Proofs.Secp256k1Verify.ARMMulCall
import Proofs.Secp256k1Verify.ARMAffineCall
import Proofs.Secp256k1Verify.PointMemory
import Proofs.Secp256k1PointMul.ARMResult
import Proofs.Secp256k1PointAffine.ARMResult

namespace Crypto.Secp256k1.Verify.ARM64
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)
open Arm64 (State)

set_option maxHeartbeats 2400000
set_option maxRecDepth 22000

variable {base} {s t u v : State}

theorem point_locals {j} (prep : PointPrepared j s t) (call : Entered (pointSite j) base t u) :
    LocalWords s.mem u.mem (s.sp) := by
  rw [call.memory,prep.memory]
  exact fun _ _ => rfl

theorem generator_inputs {k : Nat} {b : PointMul.Point} (prep : PointPrepared .generator s t) (call : Entered (pointSite .generator) base t u)
    (c : Coordinates s.mem (s.sp + 96#64) b) (key : (readLimbs s.mem (s.sp + 672#64)).value = k) :
    (readLimbs u.mem (PointMul.ARM64.scalarBuffer u).base).value = k ∧
    PointAdd.ARM64.readPoint u (PointMul.ARM64.inputBuffer u).base = PointAdd.ARM64.residues b := by
  have h := point_locals prep call
  have raw := h.point 96 (by decide) c
  have keyPtr : (PointMul.ARM64.scalarBuffer u).base = s.sp + 672#64 := (call.saved 1 (by decide)).trans prep.second
  have pt : (PointMul.ARM64.inputBuffer u).base = s.sp + 96#64 := (call.saved 0 (by decide)).trans prep.first
  constructor
  · rw [keyPtr,h.word 672 (by decide),key]
  · rw [pt]
    exact congrArg₂ (fun x (yz : Nat × Nat) => PointAdd.Point.mk x yz.1 yz.2)
      raw.x (congrArg₂ Prod.mk raw.y raw.z)

theorem generator_coordinates {k : Nat} {b : PointMul.Point} (prep : PointPrepared .generator s t) (call : Entered (pointSite .generator) base t u)
    (h : PointMul.ARM64.Result u v k b) :
    Coordinates v.mem (s.sp + 192#64) (PointMul.reference k b) := by
  have ptr : (PointMul.ARM64.outputBuffer u).base = s.sp + 192#64 := (call.saved 2 (by decide)).trans (prep.product (by decide))
  have raw := h.result
  rw [ptr] at raw
  exact ⟨congrArg PointAdd.Point.x raw,congrArg PointAdd.Point.y raw,congrArg PointAdd.Point.z raw⟩

theorem peer_inputs {k : Nat} {b : PointMul.Point} (prep : PointPrepared .peer s t) (call : Entered (pointSite .peer) base t u)
    (c : Coordinates s.mem (s.sp + 0#64) b) (key : (readLimbs s.mem (s.sp + 704#64)).value = k) :
    (readLimbs u.mem (PointMul.ARM64.scalarBuffer u).base).value = k ∧
    PointAdd.ARM64.readPoint u (PointMul.ARM64.inputBuffer u).base = PointAdd.ARM64.residues b := by
  have h := point_locals prep call
  have raw := h.point 0 (by decide) c
  have keyPtr : (PointMul.ARM64.scalarBuffer u).base = s.sp + 704#64 := (call.saved 1 (by decide)).trans prep.second
  have pt : (PointMul.ARM64.inputBuffer u).base = s.sp + 0#64 := (call.saved 0 (by decide)).trans prep.first
  constructor
  · rw [keyPtr,h.word 704 (by decide),key]
  · rw [pt]
    exact congrArg₂ (fun x (yz : Nat × Nat) => PointAdd.Point.mk x yz.1 yz.2)
      raw.x (congrArg₂ Prod.mk raw.y raw.z)

theorem peer_coordinates {k : Nat} {b : PointMul.Point} (prep : PointPrepared .peer s t) (call : Entered (pointSite .peer) base t u)
    (h : PointMul.ARM64.Result u v k b) :
    Coordinates v.mem (s.sp + 288#64) (PointMul.reference k b) := by
  have ptr : (PointMul.ARM64.outputBuffer u).base = s.sp + 288#64 := (call.saved 2 (by decide)).trans (prep.product (by decide))
  have raw := h.result
  rw [ptr] at raw
  exact ⟨congrArg PointAdd.Point.x raw,congrArg PointAdd.Point.y raw,congrArg PointAdd.Point.z raw⟩

theorem affine_bounds {q : PointMul.Point} (prep : PointPrepared .normalize s t) (call : Entered (pointSite .normalize) base t u)
    (h : Coordinates s.mem (s.sp + 384#64) q) :
    ∀ i : Fin 3, (readLimbs u.mem
      ((slotAt (s.sp) 384 96).base + BitVec.ofNat 64 (32 * i.val))).value < PointAffine.prime := by
  intro i
  exact ((point_locals prep call).point 384 (by decide) h).canonical i

theorem affine_x {addr} {q : PointMul.Point} (prep : PointPrepared .normalize s t) (call : Entered (pointSite .normalize) base t u)
    (h : Coordinates s.mem (s.sp + 384#64) q)
    (c : PointAffine.ARM64.Invocation addr u) (result : PointAffine.ARM64.Result u v c.inputPoint) :
    (readLimbs v.mem (s.sp + 480#64)).value = (PointAffine.reference ⟨q.x,q.y,q.z⟩).1 := by
  have raw := (point_locals prep call).point 384 (by decide) h
  have ptr : (PointAffine.ARM64.inputBuffer u).base = s.sp + 384#64 := (call.saved 0 (by decide)).trans prep.first
  have dst : (PointAffine.ARM64.outputBuffer u).base = s.sp + 480#64 := (call.saved 1 (by decide)).trans prep.second
  have value : PointAffine.reference c.inputPoint = PointAffine.reference ⟨q.x,q.y,q.z⟩ := by
    apply affine_decoded (c.canonical 0) (c.canonical 1) (c.canonical 2)
    all_goals rw [ptr]
    · change (readLimbs u.mem (s.sp + 384#64 + 0#64)).value = _
      rw [BitVec.add_zero,raw.x]
    · exact raw.y
    · exact raw.z
  have out := congrArg Prod.fst (result.output.trans value)
  unfold PointAffine.ARM64.readPair at out
  rw [dst] at out
  exact out

end Crypto.Secp256k1.Verify.ARM64
