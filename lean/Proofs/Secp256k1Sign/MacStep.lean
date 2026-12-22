import Proofs.Secp256k1Sign.MacRequest
import Proofs.Secp256k1Sign.Pack

namespace Crypto.Secp256k1.Sign
open Arm64 (Memory)
open Crypto.ARM64.Imported (write64_cells_outside cells_write8_outside memoryBytes32)
open EthLib.Cryptography.Hash.Hmac (hmac32)
open EthLib.Base.ByteOrder (ofBE)
open Crypto.Kzg.FrFromDigest (digestAt digestValue)

set_option maxHeartbeats 3200000
set_option maxRecDepth 21000
attribute [local irreducible] EthLib.Cryptography.Hash.Hmac.hmac hmac32

/-- The tag destination is fixed by the call site. Updating K leaves V
    intact, and updating V places the next draw at offset 88. -/
structure MacStep (m t : Memory) (sp : BitVec 64) (kind : HeaderKind)
    (reg len : BitVec 64) (c : Mac) (key : Bool) : Prop where
  upper : sp.toNat + 424 ≤ 2^64
  output : ∃ n, MacOutput (prepareMac kind m sp reg len) n sp c ∧ t = copyTag n sp key

variable {m n t : Memory} {sp reg len : BitVec 64} {kind : HeaderKind}
    {k v tail : ByteArray} {c : Mac} {key : Bool}

theorem MacStep.kept (h : MacStep m t sp kind reg len c key) (p : BitVec 64)
    (outside : p.toNat + 896 < sp.toNat ∨
      (sp.toNat + 121 ≤ p.toNat ∧ p.toNat < sp.toNat + 192) ∨ sp.toNat + 424 ≤ p.toNat) :
    t.cells p = m.cells p := by
  obtain ⟨hi,n,out,rfl⟩ := h
  have safe : MacUntouched sp p := by unfold MacUntouched;omega
  have away : 32 ≤ (p - (sp + if key then 24#64 else 88#64)).toNat := by
    cases key <;> simp only [Bool.false_eq_true,if_true,if_false] <;> bv_omega
  rw [tag_outside _ _ _ _ away,out.kept p safe]
  unfold prepareMac
  rw [write64_cells_outside _ _ _ _ (by bv_omega),write64_cells_outside _ _ _ _ (by bv_omega)]
  split
  · exact cells_write8_outside _ _ _ _ (by bv_omega)
  · rfl

theorem MacStep.slots (h : MacStep m t sp kind reg len c key) {a} (old : SlotsAt m sp a) :
    SlotsAt t sp a := by
  apply old.keep
  intro i
  apply h.kept
  right;left
  have := i.isLt
  have := h.upper
  bv_omega

theorem MacStep.state (h : MacStep m t sp kind reg len (request kind reg k v tail) key)
    (ready : RequestReady kind m sp reg len k v tail) :
    let r := request kind reg k v tail
    MacState t sp (if key then r.tag else k) (if key then v else r.tag) tail := by
  obtain ⟨hi,n,out,rfl⟩ := h
  exact ready.updated hi key out

theorem MacStep.value (h : MacStep m t sp kind reg len c false) :
    digestValue (digestAt t (sp + 88#64)) = ofBE c.tag.data.toList := by
  obtain ⟨_,n,out,rfl⟩ := h
  exact tag_value _ _ c ((tag_copied n sp false).trans out.tag)

theorem MacState.value_ready (h : MacState m sp k v tail) (reg len) :
    RequestReady .value m sp reg len k v tail := by
  exact ⟨h,by simp,by simp,by simp⟩

theorem MacState.update_ready (h : MacState m sp k v tail) (reg) :
    RequestReady .update m sp reg (BitVec.ofNat 64 (33 + tail.size)) k v tail := by
  exact ⟨h,by simp,by simp,by simp⟩

theorem MacState.initial_ready (h : MacState m sp k v tail)
    (zero : m.read8 (sp + 120#64) = 0#8) (size : tail.size = 64) (reg len) :
    RequestReady .initial m sp reg len k v tail :=
  ⟨h,fun _ => zero,fun _ => size,by simp⟩

theorem mac_value (h : MacStep m t sp .value reg len ⟨k,v⟩ false) (state : MacState m sp k v tail) :
    MacState t sp k (Mac.tag ⟨k,v⟩) tail :=
  MacStep.state (k := k) (v := v) (tail := tail) h (state.value_ready reg len)

theorem mac_update (state : MacState m sp k v tail)
    (h : MacStep m t sp .update reg (BitVec.ofNat 64 (33 + tail.size))
      ⟨k,v ++ ⟨#[UInt8.ofBitVec (reg.setWidth 8)]⟩ ++ tail⟩ true) :
    MacState t sp (Mac.tag ⟨k,v ++ ⟨#[UInt8.ofBitVec (reg.setWidth 8)]⟩ ++ tail⟩) v tail :=
  MacStep.state (k := k) (v := v) (tail := tail) h (state.update_ready reg)

end Crypto.Secp256k1.Sign
