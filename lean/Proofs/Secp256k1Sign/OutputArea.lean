import Proofs.Secp256k1Sign.Stable
import Proofs.Secp256k1Sign.Spills

namespace Crypto.Secp256k1.Sign
open Arm64 (Memory)
open Crypto.ARM64.Imported (canWrite_cells_eq)

structure OutputArea (sp dst : BitVec 64) (depth : Nat) : Prop where
  space : Space sp depth
  outside : ClearRange sp depth dst 64
  valid : dst.toNat + 64 ≤ 2^64

variable {sp dst : BitVec 64} {depth : Nat} {m n : Memory}

private theorem recover (p b : BitVec 64) : b + BitVec.ofNat 64 (p - b).toNat = p := by bv_omega

theorem OutputArea.apart (h : OutputArea sp dst depth) (off : Nat) (fit : off + 32 ≤ 1000) :
    Clear (sp + BitVec.ofNat 64 off) dst := by
  intro i
  have inside := (h.space.slot off 32 fit).2 _
    (Crypto.ARM64.Imported.caller_region_contains_offset _ (h.space.slot off 32 fit).1 i.val i.isLt)
  change (work sp depth).Contains (sp + BitVec.ofNat 64 off + BitVec.ofNat 64 i.val) at inside
  by_contra! short
  apply h.outside _ (Nat.lt_trans short (by decide : 32 < 64))
  rw [recover]
  exact inside

theorem OutputArea.write (h : OutputArea sp dst depth) (same : Stable m n sp depth)
    (off len : Nat) (fit : off + len ≤ 64) :
    n.canWrite (dst + BitVec.ofNat 64 off) len = m.canWrite (dst + BitVec.ofNat 64 off) len := by
  apply canWrite_cells_eq
  intro j hj
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact same.range h.outside _ (by omega)

theorem OutputArea.unchanged (h : OutputArea sp dst depth) (same : Stable m n sp depth)
    (p : BitVec 64) (inRange : (p - dst).toNat < 64) : n.cells p = m.cells p := by
  have c := same.range h.outside _ inRange
  simpa only [recover] using c

end Crypto.Secp256k1.Sign
