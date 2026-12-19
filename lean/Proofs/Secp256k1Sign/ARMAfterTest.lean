import Proofs.Secp256k1Sign.ARMConstantGrant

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
attribute [local irreducible] runDecoded decodedEvents advance loop reference tested framed expected
open Crypto.Secp256k1.PublicKey (valid)
open EthLib.Base.ByteOrder (ofBE)

structure SignerSetup (fast : Bool) (os : SignImage.ARM64.System) (base : BitVec 64) (a : Authority) (s : State) : Prop where
  read : SeedRead fast os base a s
  apart : TableApart (s.sp) (primePool base)
  literals : SourceTable s.mem (primePool base)
  permitted : SourceReads s.mem (primePool base)
  publish : PublishAccess s

variable {fast os base a } {s t : State}

theorem Front.accepted (h : Front fast os base a s) (setup : SignerSetup fast os base a (tested s))
    (good : valid (inputValue s) = true) :
    ∃ d e, Accepted fast os base a s d e := by
  obtain ⟨d,e,input⟩ := SigningInputs.of_valid (key := entryKey s) (entryHash s) good
  have b := decision h.entry
  have pc : (tested s).pc = base + 124#64 := by rw [b.pc,good];rfl
  have pool := h.entry.pool
  refine ⟨d,e,h,⟨setup.read.context,input,b.value.trans input.secret.symm,h.entry.key_before,
    h.entry.hash_before h.layout,setup.read.inputs,pc,pool,setup.apart,setup.literals,
    setup.read.constants pc pool setup.apart setup.permitted,b.live⟩,setup.publish⟩

theorem Front.execute_pair (fpcr fp₂ : BitVec 32) {other} (h : Front fast os base a s) (g : Front fast os base other t)
    (left : SignerSetup fast os base a (tested s)) (right : SignerSetup fast os base other (tested t))
    (same : PublicCall s t) :
    ∃ u v ev, SignPath fast os base a fpcr s ev u ∧ SignPath fast os base other fp₂ t ev v ∧ SignResult s u ∧ SignResult t v :=
  h.paired fpcr fp₂ g (h.accepted left) (g.accepted right) same

end Crypto.Secp256k1.Sign.ARM64
