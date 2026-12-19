import Proofs.Secp256k1Sign.MacStep

namespace Crypto.Secp256k1.Sign
open Arm64 (Memory)
open EthLib.Cryptography.Rfc6979 (NonceState int2octets nonceSeed nonceNext nonceReject)
open EthLib.Base.ByteOrder (ofBE)
open Crypto.Kzg.FrFromDigest (digestValue digestAt)

set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
attribute [local irreducible] EthLib.Cryptography.Hash.Hmac.hmac

def seedMaterial (key hash : Vector UInt8 32) :=
  ByteArray.mk key.toArray ++ int2octets (ofBE hash.toList % order)

theorem seed_size (key hash : Vector UInt8 32) : (seedMaterial key hash).size = 64 := by
  simp [seedMaterial,int2octets,ByteArray.size]

def k0 : ByteArray := ⟨Array.replicate 32 0⟩
def v0 : ByteArray := ⟨Array.replicate 32 1⟩

def reseed (k v tail : ByteArray) (sep : UInt8) : Mac := ⟨k,v ++ ⟨#[sep]⟩ ++ tail⟩

def advance (k v tail : ByteArray) (sep : UInt8) : NonceState :=
  let k' := (reseed k v tail sep).tag
  ⟨k',Mac.tag ⟨k',v⟩⟩

def NonceAt (m : Memory) (sp : BitVec 64) (st : NonceState) : Prop :=
  MacState m sp st.key st.value ByteArray.empty

variable {sp reg len rg lg : BitVec 64} {m n t u w : Memory} {k v tail : ByteArray}

/-- x86 and ARM use a static first message, RV64 uses the same
    update instructions as the second seed with a zero separator. -/
inductive InitialMac (m n : Memory) (sp : BitVec 64) (tail : ByteArray) : Prop where
  | fixed {reg len} (zero : m.read8 (sp + 120#64) = 0#8)
      (step : MacStep m n sp .initial reg len (reseed k0 v0 tail 0) true)
  | dynamic (step : MacStep m n sp .update 0 97 (reseed k0 v0 tail 0) true)

theorem seed_first (st : MacState m sp k0 v0 tail) (size : tail.size = 64)
    (first : InitialMac m n sp tail)
    (second : MacStep n t sp .value reg len ⟨(reseed k0 v0 tail 0).tag,v0⟩ false) :
    MacState t sp (advance k0 v0 tail 0).key (advance k0 v0 tail 0).value tail := by
  have key : MacState n sp (reseed k0 v0 tail 0).tag v0 tail := by
    cases first with
    | @fixed a b zero step =>
      exact MacStep.state (k := k0) (v := v0) (tail := tail) step (st.initial_ready zero size a b)
    | dynamic step =>
      apply mac_update (reg := 0) st
      rw [size]
      exact step
  exact mac_value second key

theorem seed_second (st : MacState m sp k v tail) (size : tail.size = 64)
    (first : MacStep m n sp .update 1 97 (reseed k v tail 1) true)
    (second : MacStep n t sp .value reg len ⟨(reseed k v tail 1).tag,v⟩ false) :
    NonceAt t sp (advance k v tail 1) := by
  have key : MacState n sp (reseed k v tail 1).tag v tail := by
    apply mac_update (reg := 1) st
    rw [size]
    exact first
  exact (mac_value second key).forget

theorem seed_machine (key hash : Vector UInt8 32)
    (st : MacState m sp k0 v0 (seedMaterial key hash))
    (first : InitialMac m n sp (seedMaterial key hash))
    (second : MacStep n t sp .value reg len
      ⟨(reseed k0 v0 (seedMaterial key hash) 0).tag,v0⟩ false)
    (third : let a := advance k0 v0 (seedMaterial key hash) 0
      MacStep t u sp .update 1 97 (reseed a.key a.value (seedMaterial key hash) 1) true)
    (last : let a := advance k0 v0 (seedMaterial key hash) 0
      MacStep u w sp .value rg lg ⟨(reseed a.key a.value (seedMaterial key hash) 1).tag,a.value⟩ false) :
    NonceAt w sp (nonceSeed order (ofBE key.toList) hash) := by
  rw [← seeded_eq]
  have a := seed_first st (seed_size _ _) first second
  exact seed_second a (seed_size _ _) third last

theorem draw_machine {st : NonceState} (state : NonceAt m sp st)
    (step : MacStep m n sp .value reg len ⟨st.key,st.value⟩ false) :
    NonceAt n sp (nonceNext st).2 ∧
    digestValue (digestAt n (sp + 88#64)) = (nonceNext st).1 :=
  ⟨mac_value step state,step.value⟩

theorem reject_machine {st : NonceState} (state : NonceAt m sp st)
    (first : MacStep m n sp .update 0 33 ⟨st.key,st.value ++ ⟨#[0]⟩⟩ true)
    (second : MacStep n t sp .value reg len
      ⟨(Mac.tag ⟨st.key,st.value ++ ⟨#[0]⟩⟩),st.value⟩ false) :
    NonceAt t sp (nonceReject st) := by
  have key : MacState n sp (Mac.tag ⟨st.key,st.value ++ ⟨#[0]⟩⟩) st.value ByteArray.empty := by
    have eq : st.value ++ ⟨#[0]⟩ ++ ByteArray.empty = st.value ++ ⟨#[0]⟩ := by simp
    have h := mac_update (reg := 0) (m := m) (t := n) (sp := sp)
      (k := st.key) (v := st.value) (tail := ByteArray.empty) state
    change MacStep m n sp .update 0 33 ⟨st.key,st.value ++ ⟨#[0]⟩ ++ ByteArray.empty⟩ true →
      MacState n sp (Mac.tag ⟨st.key,st.value ++ ⟨#[0]⟩ ++ ByteArray.empty⟩) st.value ByteArray.empty at h
    rw [eq] at h
    exact h first
  exact mac_value second key

end Crypto.Secp256k1.Sign
