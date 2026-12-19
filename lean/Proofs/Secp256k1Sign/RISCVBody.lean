import Proofs.Secp256k1Sign.RISCVSeedPair
import Proofs.Secp256k1Sign.SigningInputs

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.P256.ModAdd (Words)
open Crypto.Baseline (Authority)
open EthLib.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
attribute [local irreducible] macEntry scheduled launchEvents nonceValue
open EthLib.Cryptography.Rfc6979 (NonceState nonceNext nonceReject nonceSeed)
attribute [local irreducible] EthLib.Cryptography.Hash.Hmac.hmac EthLib.Cryptography.Hash.Hmac.hmac32
attribute [local irreducible] draw Slots.merge operand nonceNext nonceReject
attribute [local irreducible] runOps observations advance loop reference
open EthLib.Base.ByteOrder (ofBE)

inductive BodyPath (base : BitVec 64) (s : CPU) (d e : Fn) (key hash : Vector UInt8 32) :
    List (List Crypto.RISCV64.Access) → CPU → Prop where
  | run {u t x y first last}
      (seed : SeedPath base s d e (seedMaterial key hash) first u)
      (rounds : LoopPath base d e 16 u (nonceSeed order (ofBE key.toList) hash)
        ⟨false,x,y⟩ last t) :
    BodyPath base s d e key hash (first ++ last) t

structure BodyResult (base : BitVec 64) (s t : CPU) (d e : Fn) (key hash : Vector UInt8 32) (z : Slots) : Prop where
  result : LoopResult base s t d e z
  exactResult : Sign.finish z.value = reference key hash

variable {base d e key hash st z} {s t u : CPU}

theorem LoopResult.before (h : LoopResult base u t d e z) (held : Held s u)
    (same : Stable s.mem u.mem (s.reg 2) 992) :
    LoopResult base s t d e z :=
  ⟨h.active,h.pc,h.winner,h.slots,held.then_run h.held,control_chain same held h.stable⟩

theorem SeedStart.body_pair {d₂ e₂ key₂ hash₂}
    (h : SeedStart base s d e (seedMaterial key hash))
    (g : SeedStart base t d₂ e₂ (seedMaterial key₂ hash₂))
    (one : SigningInputs key hash d e) (two : SigningInputs key₂ hash₂ d₂ e₂)
    (stack : s.reg 2 = t.reg 2) (pool : s.reg 25 = t.reg 25) :
    ∃ u w ev z z₂, BodyPath base s d e key hash ev u ∧ BodyPath base t d₂ e₂ key₂ hash₂ ev w ∧
      BodyResult base s u d e key hash z ∧ BodyResult base t w d₂ e₂ key₂ hash₂ z₂ := by
  obtain ⟨l,k,_,p,q,m,n⟩ := h.rfc_pair g stack
  obtain ⟨x,y,c⟩ := m.ready
  obtain ⟨x',y',b⟩ := n.ready
  obtain ⟨u,w,_,r,r',f,j⟩ := c.loop_pair b (by decide)
    (m.held.stack.trans (stack.trans n.held.stack.symm))
    (m.held.pool.trans (pool.trans n.held.pool.symm))
  exact ⟨_,_,_,_,_,.run p r,.run q r',⟨f.before m.held m.stable,one.selected x y⟩,
    j.before n.held n.stable,two.selected x' y'⟩

end Crypto.Secp256k1.Sign.RISCV64
