import Proofs.Ed25519PublicKey.X86CallerEncodeLeaves

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256.X86_64 (store64_outside)
open Crypto.X25519.Mul.X86_64 (stackBase)
open Crypto.X86_64 (byteView)

private theorem encoderByteAt (s : Cpu) (offset : Nat) : s.regs.get .rsp + BitVec.ofNat 64 offset =
    encodeLocalFloor s + BitVec.ofNat 64 (208 + offset) := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, encodeLocalFloor, show BitVec.ofNat 64 208 = 208#64 from rfl, BitVec.sub_add_cancel]

def encoderDestinationOffset : EncodeCall → Nat
  | .power => 208
  | .affineX | .freezeX => 240
  | .affineY | .freezeY => 272

private theorem encoderDstOffset (c : EncodeCall) (s : Cpu) (nonPower : c ≠ .power) : c.destination s =
    encodeLocalFloor s + BitVec.ofNat 64 (encoderDestinationOffset c) := by
  cases c
  · exact False.elim (nonPower rfl)
  · exact encoderByteAt s 32
  · exact encoderByteAt s 64
  · exact encoderByteAt s 32
  · exact encoderByteAt s 64

set_option maxRecDepth 8192 in
theorem encoderBranch_keepsByte {windows root auth call s}
    (branch : CallerEncodeBranch call (imageBase windows root .pointEncode) auth s)
    (live : s.ms = none) (j : Nat) (lower : 208 ≤ j) (upper : j < 560) :
    (encodeCallEntry call s).mem.read (encodeLocalFloor s + BitVec.ofNat 64 j) =
      s.mem.read (encodeLocalFloor s + BitVec.ofNat 64 j) := by
  have memory := (encodeBranch_values branch live).mem
  rw [memory, encoderLinkAddress]
  exact store64_outside _ _ _ _ (slotGap _ j 200 (by omega) (by decide) 8 (by decide) (Or.inr lower))

set_option maxRecDepth 8192 in
theorem encoderAffine_keepsByte {windows root auth call s}
    (ran : EncoderAffineRun windows root auth call s) (live : s.ms = none)
    (j : Nat) (lower : 208 ≤ j) (upper : j < 560)
    (apart : j < encoderDestinationOffset call ∨ encoderDestinationOffset call + 32 ≤ j) :
    (encodeAfter call (imageBase windows root .pointEncode) s).mem.read (encodeLocalFloor s + BitVec.ofNat 64 j) =
      s.mem.read (encodeLocalFloor s + BitVec.ofNat 64 j) := by
  let called := encodeCallEntry call s
  let p := encodeLocalFloor s + BitVec.ofNat 64 j
  have leaf : call ≠ .power := by
    rcases ran.which with h | h <;> rw [h] <;> decide
  have dst : called.regs.get .rdi = encodeLocalFloor s + BitVec.ofNat 64 (encoderDestinationOffset call) :=
    ran.native.arguments.dest.trans (encoderDstOffset call s leaf)
  have scratch : stackBase called = encodeLocalFloor s + 128#64 := by
    rw [stackBase, show called.regs.get .rsp = _ from ran.native.branch.stack, BitVec.sub_sub]
    simp only [encodeLocalFloor, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have gap : 32 ≤ (p - called.regs.get .rdi).toNat := by
    rw [dst]
    have fit : encoderDestinationOffset call < 1024 := by cases call <;> decide
    exact slotGap _ j _ (by omega) fit 32 (by decide) apart
  have safe : 64 ≤ (p - stackBase called).toNat := by
    rw [scratch]
    exact slotGap _ j 128 (by omega) (by decide) 64 (by decide) (Or.inr (by omega))
  have cells := ran.value.outside p gap (fun _ => safe)
  exact (congrArg Prod.snd (Option.some.inj cells)).trans (encoderBranch_keepsByte ran.native.branch live j lower upper)

theorem encoderFreeze_keepsByte {windows root auth call s}
    (ran : EncoderFreezeRun windows root auth call s) (live : s.ms = none)
    (j : Nat) (lower : 208 ≤ j) (upper : j < 560)
    (apart : j < encoderDestinationOffset call ∨ encoderDestinationOffset call + 32 ≤ j) :
    (encodeAfter call (imageBase windows root .pointEncode) s).mem.read (encodeLocalFloor s + BitVec.ofNat 64 j) =
      s.mem.read (encodeLocalFloor s + BitVec.ofNat 64 j) := by
  let called := encodeCallEntry call s
  let p := encodeLocalFloor s + BitVec.ofNat 64 j
  have leaf : call ≠ .power := by
    rcases ran.which with h | h <;> rw [h] <;> decide
  have dst : called.regs.get .rdi = encodeLocalFloor s + BitVec.ofNat 64 (encoderDestinationOffset call) :=
    ran.native.arguments.dest.trans (encoderDstOffset call s leaf)
  have gap : 32 ≤ (p - called.regs.get .rdi).toNat := by
    rw [dst]
    have fit : encoderDestinationOffset call < 1024 := by cases call <;> decide
    exact slotGap _ j _ (by omega) fit 32 (by decide) apart
  have cells := ran.value.outside p gap
  exact (congrArg Prod.snd (Option.some.inj cells)).trans (encoderBranch_keepsByte ran.native.branch live j lower upper)

theorem encoderAtField_kept {s t : Cpu} (offset : Nat)
    (same : ∀ j : Fin 32, t.mem.read (encodeLocalFloor s + BitVec.ofNat 64 (offset + j.val)) =
      s.mem.read (encodeLocalFloor s + BitVec.ofNat 64 (offset + j.val))) :
    fieldAt t (encodeLocalFloor s + BitVec.ofNat 64 offset) = fieldAt s (encodeLocalFloor s + BitVec.ofNat 64 offset) := by
  apply fieldAt_agrees
  intro j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact congrArg (fun b : BitVec 8 => some (none, b)) (same j)

end Crypto.Ed25519.PublicKey.X86_64
