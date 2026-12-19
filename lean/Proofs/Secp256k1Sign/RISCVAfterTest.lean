import Proofs.Secp256k1Sign.RISCVConstantGrant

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
attribute [local irreducible] runOps observations advance loop reference tested framed expected
open Crypto.Secp256k1.PublicKey (valid)
open EthLib.Base.ByteOrder (ofBE)

structure SignerSetup (base : BitVec 64) (s : CPU) : Prop where
  read : SeedRead base s
  apart : TableApart (s.reg 2) (primePool base)
  literals : SourceTable s.mem (primePool base)
  permitted : SourceReads s.mem (primePool base)
  publish : PublishAccess base s

variable {base } {s t : CPU}

theorem Front.accepted (h : Front base s) (setup : SignerSetup base (tested s))
    (good : valid (inputValue s) = true) :
    ∃ d e, Accepted base s d e := by
  obtain ⟨d,e,input⟩ := SigningInputs.of_valid (key := entryKey s) (entryHash s) good
  have b := decision h.entry
  have pc : (tested s).pc = base + 460#64 := by rw [b.pc,good];rfl
  have pool := h.entry.pool
  refine ⟨d,e,h,⟨setup.read.context,input,b.value.trans input.secret.symm,h.entry.key_before,
    h.entry.hash_before h.layout,setup.read.inputs,pc,pool,setup.apart,setup.literals,
    setup.read.grants pc pool setup.permitted⟩,setup.publish⟩

theorem Front.execute_pair (h : Front base s) (g : Front base t)
    (left : SignerSetup base (tested s)) (right : SignerSetup base (tested t))
    (same : PublicCall s t) :
    ∃ u v ev, SignPath base s ev u ∧ SignPath base t ev v ∧ SignResult s u ∧ SignResult t v :=
  h.paired g (h.accepted left) (g.accepted right) same

end Crypto.Secp256k1.Sign.RISCV64
