import Proofs.Ed25519PublicKey.RISCV64ReboundEncodeDispatch
import Proofs.Ed25519PublicKey.RISCV64CallerEncodePower

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)

structure ReboundEncoderImages (s : CPU) : Prop where
  encoder : CallerText encodeInstructions (s.pc + 3952#64) 158 s
  power : CallerText powerInstructions (s.pc + 4736#64) 178 s
  mul : CallerText FieldOperation.mul.image (s.pc + 5104#64) 660 s
  freeze : CallerText freezeImage (s.pc + 4912#64) 186 s
  exp : ∀ j : Fin 4, ExponentWordMemory s (s.pc + 6152#64 + BitVec.ofNat 64 (8 * j.val))

private theorem rootAreaAdd (p : Addr) : (p + 1360#64) - 208#64 = p + 1152#64 := by
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem stackDelta (p a b : Addr) : p + a - (p + b) = a - b := by
  apply BitVec.sub_eq_iff_eq_add.mpr
  calc
    p + a = a + p := by ac_rfl
    _ = ((a - b) + b) + p := by rw [BitVec.sub_add_cancel]
    _ = (a - b) + (p + b) := by ac_rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem reboundEncoderMemory {s t : CPU} {P : Addr → Prop}
    (images : ReboundEncoderImages s)
    (out : EncodeDestination s (s.reg 11#5))
    (area : PointByteArea s (s.reg 2#5 - 1664#64) 1664)
    (even : s.pc.toNat % 2 = 0)
    (ran : BorrowedPhase P s t)
    (pc : t.pc = s.pc + 3952#64)
    (stack : t.reg 2#5 = reservedStack s 192)
    (ptr : t.reg 11#5 = reservedStack s 192 + 64#64)
    (dst : t.reg 10#5 = s.reg 11#5) :
    EncoderMemory t.pc (reservedStack t 96) (t.reg 11#5) (t.reg 10#5) t := by
  let frame := s.reg 2#5 - 1664#64
  have origin : reservedStack s 192 = frame + 1360#64 := by
    unfold reservedStack frame
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have locals : reservedStack t 96 = frame + 1152#64 := by
    rw [reservedStack, stack, origin]
    exact rootAreaAdd frame
  have point : t.reg 11#5 = frame + 1424#64 := by rw [ptr, origin, BitVec.add_assoc]; rfl
  have powerArea : reservedStack t 96 - 176#64 = frame + 976#64 := by
    rw [locals]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have scratch : reservedStack t 96 - 176#64 - 64#64 = frame + 912#64 := by
    rw [powerArea]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have mulArea : reservedStack t 96 - 64#64 = frame + 1088#64 := by
    rw [locals]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have fs : PointByteArea t frame 1664 := by
    obtain ⟨_, r⟩ := ran
    exact area.copy r.permissions r.keepsRead
  have destination := out.follow ran
  obtain ⟨_, path⟩ := ran
  have encText := images.encoder.native path
  have powText := images.power.native path
  have mulText := images.mul.native path
  have freezeText := images.freeze.native path
  have memory : EncoderMemory t.pc (reservedStack t 96) (t.reg 11#5) (t.reg 10#5) t := by
    refine ⟨pc.symm ▸ encText, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, dst.symm ▸ destination, ?_, ?_⟩
    · rw [pc, BitVec.add_assoc]; exact powText
    · rw [pc, BitVec.add_assoc]; exact mulText
    · rw [pc, BitVec.add_assoc]; exact freezeText
    · rw [pc]; exact forwardEven s.pc 3952 even (by decide)
    · rw [locals]; exact fs.slice 1152 208 (by decide) (by decide) (by decide)
    · rw [powerArea]; exact fs.slice 976 176 (by decide) (by decide) (by decide)
    · rw [scratch]; exact fs.slice 912 64 (by decide) (by decide) (by decide)
    · rw [mulArea]; exact fs.slice 1088 64 (by decide) (by decide) (by decide)
    · rw [point]; exact fs.slice 1424 128 (by decide) (by decide) (by decide)
    · intro j
      rw [pc, BitVec.add_assoc s.pc]
      exact ⟨(images.exp j).ram, (images.exp j).aligned, path.keepsRead _ _ (images.exp j).read⟩
    · intro j
      rw [point, powerArea, BitVec.add_assoc, BitVec.add_assoc, stackDelta]
      exact (show ∀ k : Fin 32, 32 ≤ (1424#64 + (64#64 + BitVec.ofNat 64 k.val) - 976#64).toNat by decide +kernel) j
  exact memory

end Crypto.Ed25519.PublicKey.RISCV64
