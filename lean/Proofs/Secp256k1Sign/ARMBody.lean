import Proofs.Secp256k1Sign.ARMSeedPair
import Proofs.Secp256k1Sign.SigningInputs

namespace Crypto.Secp256k1.Sign.ARM64
open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open ECDH.ARM64 (Reads)
open Crypto.P256.ModAdd.ARM64 (WriteBlock)
open Crypto.P256.ModAdd (Words)
open Crypto.Baseline (Authority)
open EthLib.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
attribute [local irreducible] macEntry scheduled launchEvents nonceValue
open EthLib.Cryptography.Rfc6979 (NonceState nonceNext nonceReject nonceSeed)
attribute [local irreducible] EthLib.Cryptography.Hash.Hmac.hmac EthLib.Cryptography.Hash.Hmac.hmac32
attribute [local irreducible] draw Slots.merge operand nonceNext nonceReject
attribute [local irreducible] runDecoded decodedEvents advance loop reference
open EthLib.Base.ByteOrder (ofBE)

inductive BodyPath (fast : Bool) (os : SignImage.ARM64.System) (base : BitVec 64) (a : Authority) (fpcr : BitVec 32) (s : State) (d e : Fn) (key hash : Vector UInt8 32) :
    List Crypto.ARM64.Imported.InstructionObservation → State → Prop where
  | run {u t x y first last}
      (seed : SeedPath fast os base a fpcr s d e (seedMaterial key hash) first u)
      (rounds : LoopPath fast os base a fpcr d e 16 u (nonceSeed order (ofBE key.toList) hash)
        ⟨false,x,y⟩ last t) :
    BodyPath fast os base a fpcr s d e key hash (first ++ last) t

structure BodyResult (fast : Bool) (os : SignImage.ARM64.System) (base : BitVec 64) (a : Authority) (s t : State) (d e : Fn) (key hash : Vector UInt8 32) (z : Slots) : Prop where
  result : LoopResult fast os base a s t d e z
  exactResult : Sign.finish z.value = reference key hash

variable {fast os base a fpcr d e key hash st z} {s t u : State}

theorem LoopResult.before (h : LoopResult fast os base a u t d e z) (held : Held s u)
    (same : Stable s.mem u.mem (s.sp) 928) :
    LoopResult fast os base a s t d e z :=
  ⟨h.active,h.pc,h.winner,h.slots,held.then_run h.held,control_chain same held h.stable⟩

theorem SeedStart.body_pair (fpcr fp₂ : BitVec 32) {other d₂ e₂ key₂ hash₂}
    (h : SeedStart fast os base a s d e (seedMaterial key hash))
    (g : SeedStart fast os base other t d₂ e₂ (seedMaterial key₂ hash₂))
    (one : SigningInputs key hash d e) (two : SigningInputs key₂ hash₂ d₂ e₂)
    (stack : s.sp = t.sp) (pool : s.readReg64 .x26 = t.readReg64 .x26) :
    ∃ u w ev z z₂, BodyPath fast os base a fpcr s d e key hash ev u ∧ BodyPath fast os base other fp₂ t d₂ e₂ key₂ hash₂ ev w ∧
      BodyResult fast os base a s u d e key hash z ∧ BodyResult fast os base other t w d₂ e₂ key₂ hash₂ z₂ := by
  obtain ⟨l,k,_,p,q,m,n⟩ := h.rfc_pair fpcr fp₂ g stack
  obtain ⟨x,y,c⟩ := m.ready
  obtain ⟨x',y',b⟩ := n.ready
  obtain ⟨u,w,_,r,r',f,j⟩ := c.loop_pair fpcr fp₂ b (by decide)
    (m.held.stack.trans (stack.trans n.held.stack.symm))
    (m.held.pool.trans (pool.trans n.held.pool.symm))
  exact ⟨_,_,_,_,_,.run p r,.run q r',⟨f.before m.held m.stable,one.selected x y⟩,
    j.before n.held n.stable,two.selected x' y'⟩

end Crypto.Secp256k1.Sign.ARM64
