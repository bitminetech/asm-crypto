import Proofs.Ed25519PublicKey.X86CallerPointOutput
import Proofs.Ed25519PublicKey.X86CopyReturn

namespace Crypto.Ed25519.PublicKey.X86_64

open X86
open Crypto.Poly1305.X86_64 (callerStack)
open Crypto.HMACSHA256.X86_64 (savedBase)
open Crypto.X86_64 (byteView)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)

private theorem copyGap (sp : Val) (a b n : Nat) (ha : a < b) (small : b < 2048) (width : n ≤ 128) :
    n ≤ (sp + BitVec.ofNat 64 a - (sp + BitVec.ofNat 64 b)).toNat := by
  have move : sp + BitVec.ofNat 64 a - (sp + BitVec.ofNat 64 b) =
      BitVec.ofNat 64 a - BitVec.ofNat 64 b := by
    apply BitVec.sub_eq_iff_eq_add.mpr
    calc
      sp + BitVec.ofNat 64 a = sp + ((BitVec.ofNat 64 a - BitVec.ofNat 64 b) + BitVec.ofNat 64 b) := by
        rw [BitVec.sub_add_cancel]
      _ = _ := by ac_rfl
  rw [move, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a < 2^64), Nat.mod_eq_of_lt (by omega : b < 2^64),
    Nat.mod_eq_of_lt (by omega : 2^64 - b + a < 2^64)]
  omega

theorem pointOutput_apart (entry s : Cpu) (stack : s.regs.get .rsp = callerStack entry 392#64)
    (target : s.regs.get .rbx = entry.regs.get .rsp + 72#64) :
    ReadingCopy s 0 16 := by
  intro i j
  have dst : s.regs.get .rbx = s.regs.get .rsp + BitVec.ofNat 64 512 := by
    rw [target, stack, callerStack]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  unfold stackCopySource stackCopyTarget
  rw [dst]
  have position : s.regs.get .rsp + BitVec.ofNat 64 0 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val =
      s.regs.get .rsp + BitVec.ofNat 64 (8 * i.val + j.val) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact congrArg (· + BitVec.ofNat 64 (8 * i.val + j.val)) (BitVec.add_zero _)
  rw [position]
  have ii := i.isLt
  have ij := j.isLt
  exact copyGap _ _ _ _ (by omega) (by decide) (by omega)

theorem pointOutput_keepsSavedCells (entry s : Cpu) (stack : s.regs.get .rsp = callerStack entry 392#64)
    (target : s.regs.get .rbx = entry.regs.get .rsp + 72#64) (live : s.ms = none)
    (i : Fin 56) :
    let p := savedBase entry + BitVec.ofNat 64 i.val
    (byteView (run mulOutputCode s).mem).cells p = (byteView s.mem).cells p := by
  let p := savedBase entry + BitVec.ofNat 64 i.val
  have dst : s.regs.get .rbx = s.regs.get .rsp + BitVec.ofNat 64 512 := by
    rw [target, stack, callerStack]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have slot : p = s.regs.get .rsp + BitVec.ofNat 64 (392 + i.val) := by
    dsimp only [p]
    rw [stack, savedBase, callerStack, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  have hi := i.isLt
  have exterior : 128 ≤ (p - stackCopyTarget s).toNat := by
    rw [stackCopyTarget, dst, slot]
    exact copyGap _ _ _ _ (by omega) (by decide) (by decide)
  have copied := stackCopyPrefix_effect s 0 16 live (pointOutput_apart entry s stack target) 16 (by decide)
  change (byteView (run mulOutputCode s).mem).cells p = _
  rw [pointCopy_code, copied.mem]
  exact writeWords_outside _ _ _ 16 p exterior

end Crypto.Ed25519.PublicKey.X86_64
