import Proofs.Secp256k1Sign.Selection
import Reference.HMACSHA256
import EthLib.Base.Proofs.ByteOrder

namespace Crypto.Secp256k1.Sign
open Crypto.Reference
open EthLib.Cryptography.Rfc6979
open EthLib.Cryptography.Hash.Hmac (hmac hmac32 hmac_size)
open EthLib.Cryptography.Secp256k1 (Fn)
open EthLib.Base.ByteOrder (ofBE toBE_ofBE)

set_option maxRecDepth 12000
set_option maxHeartbeats 1500000
attribute [local irreducible] hmac

/-- A single HMAC call before placement in the stack frame. -/
structure Mac where
  k : ByteArray
  m : ByteArray

def Mac.key (c : Mac) : ByteList := ⟨56,24,c.k⟩
def Mac.message (c : Mac) : ByteList := ⟨128,24,c.m⟩
def Mac.tag (c : Mac) := hmac c.k c.m

def Mac.Valid (c : Mac) : Prop :=
  c.key.WellFormed ∧ c.message.WellFormed ∧
  ∃ inner digest, hmacSha256 c.key c.message 200 = .ok digest inner ∧
    ByteArray.mk digest.toArray = c.tag

theorem Mac.valid (c : Mac) (hk : c.k.size = 32) (hm : c.m.size ≤ 97) : c.Valid := by
  refine ⟨?_, ?_, hmacInner c.message (hmacKey c.key) 200, hmac32 c.k c.m, ?_, rfl⟩
  · simp [key,ByteList.WellFormed,hk]
  · simp [message,ByteList.WellFormed]; omega
  · have size : ¬200 < hmacScratchRequired c.message := by
      simp only [hmacScratchRequired,message]
      omega
    rw [hmacSha256,if_neg size]
    rfl

def seeded (key hash : Vector UInt8 32) : List Mac × NonceState :=
  let v : ByteArray := ⟨Array.replicate 32 1⟩
  let k : ByteArray := ⟨Array.replicate 32 0⟩
  let material := ByteArray.mk key.toArray ++ int2octets (ofBE hash.toList % order)
  let a : Mac := ⟨k,v ++ ⟨#[0]⟩ ++ material⟩
  let b : Mac := ⟨a.tag,v⟩
  let c : Mac := ⟨a.tag,b.tag ++ ⟨#[1]⟩ ++ material⟩
  let d : Mac := ⟨c.tag,b.tag⟩
  ([a,b,c,d],⟨c.tag,d.tag⟩)

theorem seeded_eq (key hash : Vector UInt8 32) :
    (seeded key hash).2 = nonceSeed order (ofBE key.toList) hash := by
  simp only [seeded,nonceSeed,int2octets,toBE_ofBE,Mac.tag]

def next (st : NonceState) : List Mac × Nat × NonceState :=
  let draw : Mac := ⟨st.key,st.value⟩
  let reject : Mac := ⟨st.key,draw.tag ++ ⟨#[0]⟩⟩
  let update : Mac := ⟨reject.tag,draw.tag⟩
  ([draw,reject,update], ofBE draw.tag.data.toList, ⟨reject.tag,update.tag⟩)

theorem next_eq (st : NonceState) :
    (next st).2 = ((nonceNext st).1,nonceReject (nonceNext st).2) := rfl

def rounds (d e : Fn) : Nat → NonceState → Slots → List Mac × Slots
  | 0, _, a => ([], a)
  | n+1, st, a =>
    let (events,t,st') := next st
    let (tail,result) := rounds d e n st' (a.merge (draw d e t))
    (events ++ tail,result)

theorem rounds_eq (d e : Fn) (n : Nat) (st : NonceState) (a : Slots) :
    (rounds d e n st a).2 = loop d e n st a := by
  induction n generalizing st a with
  | zero => rfl
  | succ n ih =>
    rw [rounds,loop]
    exact ih _ _

def shape (c : Mac) := (c.k.size,c.m.size)

theorem rounds_shape (d e : Fn) (n : Nat) (st : NonceState) (a : Slots)
    (hk : st.key.size = 32) (hv : st.value.size = 32) :
    (rounds d e n st a).1.map shape = (lengths n).map (fun m => (32,m)) := by
  induction n generalizing st a with
  | zero => rfl
  | succ n ih =>
    rw [rounds,lengths]
    dsimp only
    rw [List.map_append,ih _ _ (hmac_size _ _) (hmac_size _ _)]
    simp [next,shape,Mac.tag,hk,hv]
    rfl

theorem seed_shape (key hash : Vector UInt8 32) :
    (seeded key hash).1.map shape = [(32,97),(32,32),(32,97),(32,32)] := by
  simp [shape,seeded,Mac.tag,int2octets]
  simp [ByteArray.size]

def runCalls (key hash : Vector UInt8 32) (x s : BitVec 256) : List Mac × Result :=
  let scalar := ofBE key.toList
  if h : scalar < order then
    let d : Fn := ⟨scalar,h⟩
    if d = 0 then ([],.invalidKey)
    else
      let e : Fn := Fin.ofNat _ (ofBE hash.toList)
      let (seedCalls,st) := seeded key hash
      let (tail,slots) := rounds d e MAX_NONCES st ⟨false,x,s⟩
      (seedCalls ++ tail, finish slots.value)
  else ([],.invalidKey)

theorem runCalls_eq (key hash : Vector UInt8 32) (x s : BitVec 256) :
    (runCalls key hash x s).2 = reference key hash := by
  rw [← calls_eq_reference key hash x s]
  by_cases h : ofBE key.toList < order
  · simp only [runCalls,calls,dif_pos h]
    by_cases z : (⟨ofBE key.toList,h⟩ : Fn) = 0
    · simp only [if_pos z]
    · simp only [if_neg z,rounds_eq,seeded_eq]
      rfl
  · simp only [runCalls,calls,dif_neg h]

def validKey (key : Vector UInt8 32) : Bool :=
  decide (0 < ofBE key.toList ∧ ofBE key.toList < order)

def schedule (valid : Bool) : List (Nat × Nat) :=
  if valid then ([97,32,97,32] ++ lengths MAX_NONCES).map (fun m => (32,m)) else []

theorem runCalls_shape (key hash : Vector UInt8 32) (x s : BitVec 256) :
    (runCalls key hash x s).1.map shape = schedule (validKey key) := by
  by_cases h : ofBE key.toList < order
  · simp only [runCalls,dif_pos h]
    by_cases hz : (⟨ofBE key.toList,h⟩ : Fn) = 0
    · have z : ofBE key.toList = 0 := congrArg Fin.val hz
      simp only [if_pos hz]
      simp [schedule,validKey,z]
    · have nz : ofBE key.toList ≠ 0 := fun eq => hz (Fin.ext eq)
      have good : validKey key = true := decide_eq_true ⟨Nat.pos_of_ne_zero nz,h⟩
      simp only [if_neg hz,good]
      rw [List.map_append,seed_shape,rounds_shape _ _ _ _ _ (hmac_size _ _) (hmac_size _ _)]
      rfl
  · simp [runCalls,h,schedule,validKey]

theorem runCalls_valid (key hash : Vector UInt8 32) (x s : BitVec 256)
    (c : Mac) (hc : c ∈ (runCalls key hash x s).1) : c.Valid := by
  have mem := List.mem_map_of_mem (f := shape) hc
  rw [runCalls_shape] at mem
  have ok : ∀ p ∈ schedule (validKey key), p.1 = 32 ∧ p.2 ≤ 97 := by
    cases validKey key <;> decide +kernel
  exact c.valid (ok _ mem).1 (ok _ mem).2

theorem two_runs (key₁ hash₁ key₂ hash₂ : Vector UInt8 32) (x₁ s₁ x₂ s₂ : BitVec 256)
    (hvalid : validKey key₁ = validKey key₂) :
    (runCalls key₁ hash₁ x₁ s₁).1.map shape = (runCalls key₂ hash₂ x₂ s₂).1.map shape := by
  rw [runCalls_shape,runCalls_shape,hvalid]

/-- Both the full signing schedule and the invalid-key exit are reachable. -/
theorem schedules_inhabited :
    ∃ a b c : Vector UInt8 32, a ≠ b ∧ validKey a = true ∧ validKey b = true ∧ validKey c = false := by
  refine ⟨EthLib.Base.ByteOrder.toBE 32 1, EthLib.Base.ByteOrder.toBE 32 2,
    EthLib.Base.ByteOrder.toBE 32 0, ?_⟩
  decide +kernel

end Crypto.Secp256k1.Sign
