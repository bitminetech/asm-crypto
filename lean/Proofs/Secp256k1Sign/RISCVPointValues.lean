import Proofs.Secp256k1Sign.RISCVMulCall
import Proofs.Secp256k1Sign.RISCVAffineCall
import Proofs.Secp256k1Sign.PointMemory
import Proofs.Secp256k1PointMul.RISCVFinish
import Proofs.Secp256k1PointAffine.RISCVResult

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)
open Crypto.RISCV64 (CPU)

set_option maxHeartbeats 2400000
set_option maxRecDepth 22000

variable {base} {s t u v : CPU}

theorem point_locals {j} (prep : PointPrepared j s t) (call : Entered (pointSite j) base t u) :
    LocalWords s.mem u.mem (s.reg 2) := by
  rw [call.memory,prep.memory]
  exact fun _ _ => rfl

theorem mul_inputs {k : Nat} (prep : PointPrepared true s t) (call : Entered (pointSite true) base t u)
    (c : ConstantSlots s.mem (s.reg 2)) (key : (readLimbs s.mem (s.reg 2 + 488#64)).value = k) :
    (readLimbs u.mem (PointMul.RISCV64.exponent u).base).value = k ∧
    PointAdd.RISCV64.pointAt u (PointMul.RISCV64.input u).base = PointAdd.RISCV64.residues generator := by
  have h := point_locals prep call
  have raw := h.generator c
  have keyPtr : (PointMul.RISCV64.exponent u).base = s.reg 2 + 488#64 := (call.saved 11 (by decide)).trans prep.second
  have pt : (PointMul.RISCV64.input u).base = s.reg 2 + 520#64 := (call.saved 10 (by decide)).trans prep.first
  constructor
  · rw [keyPtr,h.word 488 (by decide),key]
  · rw [pt]
    exact congrArg₂ (fun x (yz : Nat × Nat) => PointAdd.Point.mk x yz.1 yz.2)
      raw.x (congrArg₂ Prod.mk raw.y raw.z)

theorem mul_coordinates {k : Nat} (prep : PointPrepared true s t) (call : Entered (pointSite true) base t u)
    (h : PointMul.RISCV64.Result u v (PointMul.reference k generator)) :
    Coordinates v.mem (s.reg 2 + 616#64) (PointMul.reference k generator) := by
  have ptr : (PointMul.RISCV64.output u).base = s.reg 2 + 616#64 := (call.saved 12 (by decide)).trans (prep.product rfl)
  have raw := h.value
  rw [ptr] at raw
  exact ⟨congrArg PointAdd.Point.x raw,congrArg PointAdd.Point.y raw,congrArg PointAdd.Point.z raw⟩

theorem affine_bounds {q : PointMul.Point} (prep : PointPrepared false s t) (call : Entered (pointSite false) base t u)
    (h : Coordinates s.mem (s.reg 2 + 616#64) q) :
    ∀ i : Fin 3, (readLimbs u.mem
      ((slotAt (s.reg 2) 616 96).base + BitVec.ofNat 64 (32 * i.val))).value < PointAffine.prime := by
  intro i
  exact ((point_locals prep call).product h).canonical i

theorem affine_x {addr} {q : PointMul.Point} (prep : PointPrepared false s t) (call : Entered (pointSite false) base t u)
    (h : Coordinates s.mem (s.reg 2 + 616#64) q)
    (c : PointAffine.RISCV64.Invocation addr u) (result : PointAffine.RISCV64.Result u v c.inputPoint) :
    (readLimbs v.mem (s.reg 2 + 712#64)).value = (PointAffine.reference ⟨q.x,q.y,q.z⟩).1 := by
  have raw := (point_locals prep call).product h
  have ptr : (PointAffine.RISCV64.inputBuffer u).base = s.reg 2 + 616#64 := (call.saved 10 (by decide)).trans prep.first
  have dst : (PointAffine.RISCV64.outputBuffer u).base = s.reg 2 + 712#64 := (call.saved 11 (by decide)).trans prep.second
  have value : PointAffine.reference c.inputPoint = PointAffine.reference ⟨q.x,q.y,q.z⟩ := by
    apply affine_decoded (c.canonical 0) (c.canonical 1) (c.canonical 2)
    all_goals rw [ptr]
    · change (readLimbs u.mem (s.reg 2 + 616#64 + 0#64)).value = _
      rw [BitVec.add_zero,raw.x]
    · exact raw.y
    · exact raw.z
  have out := congrArg Prod.fst (result.output.trans value)
  unfold PointAffine.RISCV64.readPair at out
  rw [dst] at out
  exact out

end Crypto.Secp256k1.Sign.RISCV64
