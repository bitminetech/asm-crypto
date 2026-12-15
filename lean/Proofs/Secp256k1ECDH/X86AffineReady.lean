import Proofs.Secp256k1ECDH.X86AffineRun

namespace Crypto.Secp256k1.ECDH.X86_64
open Crypto.Secp256k1.PublicKey (valid generator)

open X86
open Crypto.Baseline (Authority)
open Crypto.P256.ModMul.X86_64 (readLimbs)

set_option maxRecDepth 23000
set_option maxHeartbeats 3000000

/-- The affine child returns to the serializer with its coordinates in the caller frame. -/
theorem affine_ready {base : Val} {a : Authority} {s t out : Cpu} {q : PointMul.Point}
    [Prefix s] (c : Entry base a s) (place : Placement base a s) (yes : valid (inputValue s) = true)
    (mul : PointMul.X86_64.Result (mulEntered s) t q)
    (inv : PointAffine.X86_64.Invocation (affineBase base) a (affineEntered t))
    (result : PointAffine.X86_64.Result (affineEntered t) out inv.inputPoint) :
    out.rip = base + BitVec.ofNat 64 (Child.affine.site + 5) ∧
    out.regs.get .rsp = s.regs.get .rsp - 344#64 ∧ out.ms = none ∧
    out.regs.get .rbp = s.regs.get .rdx ∧
    (readLimbs out.mem (out.regs.get .rsp + 224#64)).value = (PointAffine.reference ⟨q.x, q.y, q.z⟩).1 ∧
    (readLimbs out.mem (out.regs.get .rsp + 256#64)).value = (PointAffine.reference ⟨q.x, q.y, q.z⟩).2 := by
  have e := enter_affine c place yes mul
  have sp : out.regs.get .rsp = t.regs.get .rsp := by rw [result.stack, e.stack, BitVec.sub_add_cancel]
  have addr : (PointAffine.X86_64.outputBuffer (affineEntered t)).base = out.regs.get .rsp + 224#64 := by
    change (affineEntered t).regs.get .rsi = _
    rw [e.result, sp]
    rfl
  have value := result.output.trans (affine_reference inv (affine_input c place yes mul))
  have x := congrArg Prod.fst value
  have y := congrArg Prod.snd value
  change (readLimbs out.mem (PointAffine.X86_64.outputBuffer (affineEntered t)).base).value = _ at x
  change (readLimbs out.mem ((PointAffine.X86_64.outputBuffer (affineEntered t)).base + 32#64)).value = _ at y
  rw [addr] at x y
  rw [BitVec.add_assoc] at y
  have pointer : out.regs.get .rbp = s.regs.get .rdx := by
    have kept := result.registers ⟨1, by decide⟩
    have held := mul.registers ⟨1, by decide⟩
    change out.regs.get .rbp = (affineEntered t).regs.get .rbp at kept
    change t.regs.get .rbp = (mulEntered s).regs.get .rbp at held
    exact kept.trans (e.scalar.trans (held.trans ((enter_mul c place yes).scalar.trans (prepare_mul c yes).output)))
  exact ⟨result.returns.trans e.link, sp.trans (mul_return_stack c place yes mul), result.live, pointer, x, y⟩

end Crypto.Secp256k1.ECDH.X86_64
