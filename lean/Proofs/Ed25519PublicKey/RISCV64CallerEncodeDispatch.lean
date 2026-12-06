import Proofs.Ed25519PublicKey.RISCV64CallerPointMul
import Proofs.Ed25519PublicKey.RISCV64CallerEncode

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)

structure CallerEncoderImages (s : CPU) : Prop where
  encoder : CallerText encodeInstructions (s.pc + 3936#64) 158 s
  power : CallerText powerInstructions (s.pc + 4720#64) 178 s
  mul : CallerText FieldOperation.mul.image (s.pc + 5088#64) 660 s
  freeze : CallerText freezeImage (s.pc + 4896#64) 186 s
  exp : ∀ j : Fin 4, ExponentWordMemory s (s.pc + 6136#64 + BitVec.ofNat 64 (8 * j.val))

structure CallerEncoderDispatch (s : CPU) : Prop where
  memory : EncoderMemory (publicKeyEncodeEntry s).pc (reservedStack (publicKeyEncodeEntry s) 96)
    ((publicKeyEncodeEntry s).reg 11#5) ((publicKeyEncodeEntry s).reg 10#5) (publicKeyEncodeEntry s)
  call : SegmentAccess publicKeyEncodeImage publicKeyEncodeCall (publicKeyMultiplied s) (publicKeyEncodeEntry s)
  path : BorrowedPhase (publicKeyScope s).protected s (publicKeyEncodeEntry s)
  pc : (publicKeyEncodeEntry s).pc = s.pc + 3936#64
  ret : (publicKeyEncodeEntry s).reg 1#5 = s.pc + 62#64
  stack : (publicKeyEncodeEntry s).reg 2#5 = reservedStack s 192
  point : (publicKeyEncodeEntry s).reg 11#5 = reservedStack s 192 + 64#64
  dst : (publicKeyEncodeEntry s).reg 10#5 = s.reg 11#5

private theorem encodeStackKeeps (s : CPU) : (publicKeyEncodeEntry s).reg 2#5 = (publicKeyMultiplied s).reg 2#5 :=
  execute_keeps_register publicKeyEncodeCall (publicKeyMultiplied s) 2#5 (by decide +kernel)

private theorem mulEntryOutput (s : CPU) :
    (publicKeyMultiplyEntry s).reg 8#5 = (publicKeyExpanded s).reg 8#5 :=
  execute_keeps_register publicKeyMultiplyCall (publicKeyExpanded s) 8#5 (by decide +kernel)

private theorem rootAreaAdd (p : Addr) : (p + 1360#64) - 208#64 = p + 1152#64 := by
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem stackDelta (p a b : Addr) : p + a - (p + b) = a - b := by
  apply BitVec.sub_eq_iff_eq_add.mpr
  calc
    p + a = a + p := by ac_rfl
    _ = ((a - b) + b) + p := by rw [BitVec.sub_add_cancel]
    _ = (a - b) + (p + b) := by ac_rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem publicKeyEncoder_dispatch {s : CPU}
    (entry : PublicKeyEntryMemory s) (images : CallerEncoderImages s)
    (out : EncodeDestination s (s.reg 11#5))
    (read : ∀ j < 1664, s.mem.canRead ((s.reg 2#5 - 1664#64) + BitVec.ofNat 64 j) 1 = true)
    (e : PointCoreABI (publicKeyExpandEntry s) (publicKeyExpanded s))
    (m : PointCoreABI (publicKeyMultiplyEntry s) (publicKeyMultiplied s))
    (prior : BorrowedPhase (publicKeyScope s).protected s (publicKeyMultiplied s))
    (rights : ScopedPermissions (publicKeyScope s) s.mem) : CallerEncoderDispatch s := by
  let frame := s.reg 2#5 - 1664#64
  let t := publicKeyEncodeEntry s
  have base : CallerText publicKeyInstructions s.pc 96 s :=
    ⟨entry.text, entry.textRAM, entry.executable, by decide +kernel⟩
  have source : CallerText publicKeyInstructions s.pc 96 (publicKeyMultiplied s) := by
    obtain ⟨_, ran⟩ := prior
    exact base.native ran
  have site : (publicKeyMultiplied s).pc = s.pc + 54#64 :=
    m.returns.trans (publicKey_multiplyLink s e.returns)
  have even : (publicKeyMultiplied s).pc.toNat % 2 = 0 := by
    rw [site]
    exact forwardEven s.pc 54 entry.pcEven (by decide)
  have split : publicKeyInstructions.take 23 ++ publicKeyEncodeImage ++ publicKeyInstructions.drop 26 =
      publicKeyInstructions := by decide +kernel
  have call : SegmentAccess publicKeyEncodeImage publicKeyEncodeCall (publicKeyMultiplied s) t :=
    segmentFromLoadedText s.pc (publicKeyInstructions.take 23) publicKeyEncodeImage (publicKeyInstructions.drop 26)
      publicKeyEncodeCall site even (by rw [split]; exact source.loaded) 96 source.ram source.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
      (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)
  have last := borrowedSegmentFromPermissions call (by decide +kernel) (by decide +kernel) publicKeyEncode_decode
    (rights.preserved prior.permissions)
  have ran : BorrowedPhase (publicKeyScope s).protected s t := prior.trans last
  have pc : t.pc = s.pc + 3936#64 := by rw [show t.pc = _ from (top_encode s).1, site, BitVec.add_assoc]; rfl
  have ret : t.reg 1#5 = s.pc + 62#64 := by
    rw [show t.reg 1#5 = _ from (top_encode s).2, site, BitVec.add_assoc]
    rfl
  have parent : (publicKeyMultiplied s).reg 2#5 = reservedStack s 192 :=
    m.stack.trans ((publicKeyMultiply_entryStack s).trans (e.stack.trans (publicKeyExpand_entryStack s)))
  have stack : t.reg 2#5 = reservedStack s 192 := (encodeStackKeeps s).trans parent
  have ptr : t.reg 11#5 = reservedStack s 192 + 64#64 :=
    (publicKeyEncode_callArgs s).2.1.trans (congrArg (· + 64#64) parent)
  have dst : t.reg 10#5 = s.reg 11#5 :=
    (publicKeyEncode_callArgs s).1.trans ((m.regs ⟨1, by decide⟩).trans
      ((mulEntryOutput s).trans ((e.regs ⟨1, by decide⟩).trans (publicKeyExpand_callArgs s).1)))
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
    exact (rootStackArea entry read).copy r.permissions r.keepsRead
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
    · rw [pc]; exact forwardEven s.pc 3936 entry.pcEven (by decide)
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
  exact ⟨memory, call, ⟨_, path⟩, pc, ret, stack, ptr, dst⟩

end Crypto.Ed25519.PublicKey.RISCV64
