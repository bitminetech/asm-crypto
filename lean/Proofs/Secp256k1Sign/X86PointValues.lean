import Proofs.Secp256k1Sign.X86MulCall
import Proofs.Secp256k1Sign.X86AffineCall
import Proofs.Secp256k1Sign.PointMemory
import Proofs.Secp256k1PointMul.X86Finish
import Proofs.Secp256k1PointAffine.X86Result

namespace Crypto.Secp256k1.Sign.X86_64
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)
open X86
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)

set_option maxHeartbeats 2400000
set_option maxRecDepth 22000

variable {os base} {s t u v : Cpu}

theorem point_locals {j} (prep : PointPrepared j s t) (call : Entered os (pointSite j) base t u) :
    LocalWords (byteView s.mem) (byteView u.mem) (s.regs.get .rsp) := by
  rw [call.memory,prep.memory,byteView_write64,prep.saved .rsp (by decide) (by decide) (by decide) (by decide)]
  intro p hp
  exact Crypto.ARM64.Imported.write64_cells_outside _ _ _ _ (by bv_omega)

theorem mul_inputs {k : Nat} (prep : PointPrepared true s t) (call : Entered os (pointSite true) base t u)
    (c : ConstantSlots (byteView s.mem) (s.regs.get .rsp)) (key : (readLimbs (byteView s.mem) (s.regs.get .rsp + 488#64)).value = k) :
    (readLimbs (byteView u.mem) (PointMul.X86_64.exponent u).base).value = k ∧
    PointAdd.X86_64.pointAt u (PointMul.X86_64.input u).base = PointAdd.X86_64.residues generator := by
  have h := point_locals prep call
  have raw := h.generator c
  have keyPtr : (PointMul.X86_64.exponent u).base = s.regs.get .rsp + 488#64 := (call.saved .rsi (by decide)).trans prep.second
  have pt : (PointMul.X86_64.input u).base = s.regs.get .rsp + 520#64 := (call.saved .rdi (by decide)).trans prep.first
  constructor
  · rw [keyPtr,h.word 488 (by decide),key]
  · rw [pt]
    exact congrArg₂ (fun x (yz : Nat × Nat) => PointAdd.Point.mk x yz.1 yz.2)
      raw.x (congrArg₂ Prod.mk raw.y raw.z)

theorem mul_coordinates {k : Nat} (prep : PointPrepared true s t) (call : Entered os (pointSite true) base t u)
    (h : PointMul.X86_64.Result u v (PointMul.reference k generator)) :
    Coordinates (byteView v.mem) (s.regs.get .rsp + 616#64) (PointMul.reference k generator) := by
  have ptr : (PointMul.X86_64.output u).base = s.regs.get .rsp + 616#64 := (call.saved .rdx (by decide)).trans (prep.product rfl)
  have raw := h.value
  rw [ptr] at raw
  exact ⟨congrArg PointAdd.Point.x raw,congrArg PointAdd.Point.y raw,congrArg PointAdd.Point.z raw⟩

theorem x86_limbs (m : Mem) (p : Val) :
    Crypto.P256.ModMul.X86_64.readLimbs m p = readLimbs (byteView m) p := by
  simp only [Crypto.P256.ModMul.X86_64.readLimbs,readLimbs,byteView_read64]

theorem affine_bounds {q : PointMul.Point} (prep : PointPrepared false s t) (call : Entered os (pointSite false) base t u)
    (h : Coordinates (byteView s.mem) (s.regs.get .rsp + 616#64) q) :
    ∀ i : Fin 3, (Crypto.P256.ModMul.X86_64.readLimbs u.mem
      ((slotAt (s.regs.get .rsp) 616 96).base + BitVec.ofNat 64 (32 * i.val))).value < PointAffine.prime := by
  intro i
  rw [x86_limbs]
  exact ((point_locals prep call).product h).canonical i

theorem affine_x {a addr} {q : PointMul.Point} (prep : PointPrepared false s t) (call : Entered os (pointSite false) base t u)
    (h : Coordinates (byteView s.mem) (s.regs.get .rsp + 616#64) q)
    (c : PointAffine.X86_64.Invocation addr a u) (result : PointAffine.X86_64.Result u v c.inputPoint) :
    (readLimbs (byteView v.mem) (s.regs.get .rsp + 712#64)).value = (PointAffine.reference ⟨q.x,q.y,q.z⟩).1 := by
  have raw := (point_locals prep call).product h
  have ptr : (PointAffine.X86_64.inputBuffer u).base = s.regs.get .rsp + 616#64 := (call.saved .rdi (by decide)).trans prep.first
  have dst : (PointAffine.X86_64.outputBuffer u).base = s.regs.get .rsp + 712#64 := (call.saved .rsi (by decide)).trans prep.second
  have value : PointAffine.reference c.inputPoint = PointAffine.reference ⟨q.x,q.y,q.z⟩ := by
    apply affine_decoded (c.canonical 0) (c.canonical 1) (c.canonical 2)
    all_goals rw [ptr,x86_limbs]
    · change (readLimbs (byteView u.mem) (s.regs.get .rsp + 616#64 + 0#64)).value = _
      rw [BitVec.add_zero,raw.x]
    · exact raw.y
    · exact raw.z
  have out := congrArg Prod.fst (result.output.trans value)
  unfold PointAffine.X86_64.readPair at out
  rw [dst,x86_limbs] at out
  exact out

end Crypto.Secp256k1.Sign.X86_64
