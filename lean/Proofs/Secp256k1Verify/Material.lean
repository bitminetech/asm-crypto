import Proofs.Secp256k1Verify.Stable
import Proofs.Secp256k1Sign.ConstantSlots

namespace Crypto.Secp256k1.Verify
open Arm64 (Memory)
open Crypto.Kzg.FrFromDigest (digestAt digestValue)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Sign (order SourceTable)
set_option maxHeartbeats 1200000

structure Request where
  hash : BitVec 64
  sig : BitVec 64
  e : Nat
  r : Nat
  z : Nat

structure Material (m : Memory) (sp : BitVec 64) (depth : Nat) (table : BitVec 64)
    (d : Request) : Prop where
  hashClear : ClearRange sp depth d.hash 32
  rClear : ClearRange sp depth d.sig 32
  sClear : ClearRange sp depth (d.sig + 32#64) 32
  tableClear : ClearRange sp depth table 464
  hash : digestValue (digestAt m d.hash) = d.e
  first : digestValue (digestAt m d.sig) = d.r
  second : digestValue (digestAt m (d.sig + 32#64)) = d.z
  literals : SourceTable m table
  half : (readLimbs m (table + 432#64)).value = order / 2

variable {m n : Memory} {sp table p : BitVec 64} {depth size off : Nat} {d : Request}

theorem Stable.canRead (h : Stable m n sp depth) (clear : ClearRange sp depth p size)
    (i bytes : Nat) (hi : i + bytes ≤ size) :
    n.canRead (p + BitVec.ofNat 64 i) bytes = m.canRead (p + BitVec.ofNat 64 i) bytes := by
  apply Crypto.ARM64.Imported.canRead_cells_eq
  intro j hj
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact h.range clear _ (by omega)

theorem Material.transfer (h : Material m sp depth table d) (k : Stable m n sp depth) :
    Material n sp depth table d := by
  have keep (q : BitVec 64) (c : ClearRange sp depth q 32) :
      digestAt n q = digestAt m q := Sign.digest_kept (fun i => k.range c _ i.isLt)
  refine ⟨h.hashClear,h.rClear,h.sClear,h.tableClear,?_,?_,?_,⟨?_,?_,?_,?_⟩,?_⟩
  · rw [keep _ h.hashClear,h.hash]
  · rw [keep _ h.rClear,h.first]
  · rw [keep _ h.sClear,h.second]
  · rw [k.block h.tableClear 176 (by decide),h.literals.square]
  · rw [k.block h.tableClear 208 (by decide),h.literals.x]
  · rw [k.block h.tableClear 240 (by decide),h.literals.y]
  · rw [k.block h.tableClear 40 (by decide),h.literals.z]
  · rw [k.block h.tableClear 432 (by decide),h.half]

theorem slot_update (w : Space sp depth) (fits : off + 32 ≤ 832)
    (outside : ∀ q, 32 ≤ (q - (sp + BitVec.ofNat 64 off)).toNat → n.cells q = m.cells q) :
    BufferUpdate m n sp depth off 32 := by
  refine ⟨w,fits,?_⟩
  intro p _ away
  have := w.upper
  apply outside
  bv_omega

end Crypto.Secp256k1.Verify
