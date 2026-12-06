import Proofs.Ed25519PublicKey.RISCV64PointCoreFrame

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (savedBase reservedStack)
open Crypto.SHA512Block.RISCV64 (wordOffset)

def pointRoundOutputOffset : PointOperation → Nat
  | .addition => 128
  | .doubling => 0

private def frameDestination (f : PointOperation) : DataArg → Nat
  | .stack off => off
  | .result off => f.locals + 112 + pointRoundOutputOffset f + off

private theorem cancelBase (p a b : Addr) : p + a - (p + b) = a - b := by
  apply BitVec.sub_eq_iff_eq_add.mpr
  calc
    p + a = a + p := BitVec.add_comm _ _
    _ = ((a - b) + b) + p := by rw [BitVec.sub_add_cancel]
    _ = _ := by ac_rfl

private theorem savedFromLocal (f : PointOperation) (s : CPU) : savedBase s =
    reservedStack s f.locals + BitVec.ofNat 64 f.locals := by
  unfold savedBase reservedStack
  rw [Nat.add_comm f.locals 112, BitVec.ofNat_add, ← BitVec.sub_sub, BitVec.sub_add_cancel]

private theorem addFrameDelta (f : PointOperation) (s : CPU)
    (dst : s.reg 10#5 = s.reg 2#5 + BitVec.ofNat 64 (pointRoundOutputOffset f))
    (inv : PointCoreInput f s) (a : DataArg) :
    a.address (pointOperands f s) = reservedStack s f.locals + BitVec.ofNat 64 (frameDestination f a) := by
  cases a with
  | stack off =>
    rw [DataArg.address, DataArg.base, DataArg.offset, (pointOperand_stacks f s inv).2.2]
    rfl
  | result off =>
    rw [DataArg.address, DataArg.base, DataArg.offset, inv.destination, dst, frameDestination]
    have endAddr : reservedStack s f.locals + BitVec.ofNat 64 (f.locals + 112) = s.reg 2#5 := by
      unfold reservedStack
      exact BitVec.sub_add_cancel _ _
    rw [BitVec.ofNat_add, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc, endAddr]

private theorem savedGap (f : PointOperation) (i : Fin 13) (j : Fin 8) :
    128 ≤ (BitVec.ofNat 64 f.locals + wordOffset i.val + BitVec.ofNat 64 j.val).toNat ∧
    (f = .addition → 128 ≤
      (BitVec.ofNat 64 f.locals + wordOffset i.val + BitVec.ofNat 64 j.val - 128#64).toNat) ∧
    (∀ n : Fin f.callCount, 32 ≤ (BitVec.ofNat 64 f.locals + wordOffset i.val + BitVec.ofNat 64 j.val -
      BitVec.ofNat 64 (frameDestination f (f.callAt n.val).destination)).toNat) ∧
    64 ≤ (BitVec.ofNat 64 f.locals + wordOffset i.val + BitVec.ofNat 64 j.val - (-64#64)).toNat := by
  cases f
  · refine ⟨?_, fun _ => ?_, ?_, ?_⟩
    · exact (show ∀ (i : Fin 13) (j : Fin 8), 128 ≤
        (BitVec.ofNat 64 576 + wordOffset i.val + BitVec.ofNat 64 j.val).toNat by decide +kernel) i j
    · exact (show ∀ (i : Fin 13) (j : Fin 8), 128 ≤
        (BitVec.ofNat 64 576 + wordOffset i.val + BitVec.ofNat 64 j.val - 128#64).toNat
          by decide +kernel) i j
    · exact (show ∀ (i : Fin 13) (j : Fin 8) (n : Fin PointOperation.addition.callCount), 32 ≤
        (BitVec.ofNat 64 576 + wordOffset i.val + BitVec.ofNat 64 j.val -
          BitVec.ofNat 64 (frameDestination .addition (PointOperation.addition.callAt n.val).destination)).toNat
            by decide +kernel) i j
    · exact (show ∀ (i : Fin 13) (j : Fin 8), 64 ≤
        (BitVec.ofNat 64 576 + wordOffset i.val + BitVec.ofNat 64 j.val - (-64#64)).toNat by decide +kernel) i j
  · refine ⟨?_, (fun h => nomatch h), ?_, ?_⟩
    · exact (show ∀ (i : Fin 13) (j : Fin 8), 128 ≤
        (BitVec.ofNat 64 384 + wordOffset i.val + BitVec.ofNat 64 j.val).toNat by decide +kernel) i j
    · exact (show ∀ (i : Fin 13) (j : Fin 8) (n : Fin PointOperation.doubling.callCount), 32 ≤
        (BitVec.ofNat 64 384 + wordOffset i.val + BitVec.ofNat 64 j.val -
          BitVec.ofNat 64 (frameDestination .doubling (PointOperation.doubling.callAt n.val).destination)).toNat
            by decide +kernel) i j
    · exact (show ∀ (i : Fin 13) (j : Fin 8), 64 ≤
        (BitVec.ofNat 64 384 + wordOffset i.val + BitVec.ofNat 64 j.val - (-64#64)).toNat by decide +kernel) i j

set_option maxRecDepth 8192 in
theorem pointCoreSaved_fromPointers (f : PointOperation) (s : CPU) (inv : PointCoreInput f s)
    (dst : s.reg 10#5 = s.reg 2#5 + BitVec.ofNat 64 (pointRoundOutputOffset f))
    (link : (s.reg 1#5).toNat % 2 = 0) : PointCoreSaved f s := by
  refine ⟨link, fun i j => ?_⟩
  let frame := reservedStack s f.locals
  let p := savedBase s + wordOffset i.val + BitVec.ofNat 64 j.val
  have off (b : Addr) : (p - (frame + b)).toNat =
      (BitVec.ofNat 64 f.locals + wordOffset i.val + BitVec.ofNat 64 j.val - b).toNat := by
    change (savedBase s + wordOffset i.val + BitVec.ofNat 64 j.val - (frame + b)).toNat = _
    rw [savedFromLocal f s, BitVec.add_assoc frame, BitVec.add_assoc frame, cancelBase]
  have bounds := savedGap f i j
  obtain ⟨stack, left, operands⟩ := pointOperand_stacks f s inv
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [snapshotBase, stack, off, BitVec.sub_zero]
    exact bounds.1
  · intro add
    rw [snapshotBase, left, off]
    exact bounds.2.1 add
  · intro n
    rw [addFrameDelta f s dst inv, off]
    exact bounds.2.2.1 n
  · rw [operands, BitVec.sub_eq_add_neg frame 64#64, off]
    exact bounds.2.2.2

end Crypto.Ed25519.PublicKey.RISCV64
