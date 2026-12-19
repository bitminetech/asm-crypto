import Proofs.Secp256k1Sign.X86ConstantGrant

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open ECDH.X86_64 (parentTrace)
open Crypto.P256.ModAdd (Words)
open Crypto.Baseline (Authority)
open EthLib.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
attribute [local irreducible] macEntry scheduled launchEvents nonceValue
open EthLib.Cryptography.Rfc6979 (NonceState nonceNext nonceReject nonceSeed)
attribute [local irreducible] EthLib.Cryptography.Hash.Hmac.hmac EthLib.Cryptography.Hash.Hmac.hmac32
attribute [local irreducible] draw Slots.merge operand nonceNext nonceReject
attribute [local irreducible] runOps parentTrace advance loop reference tested framed expected
open Crypto.Secp256k1.PublicKey (valid)
open EthLib.Base.ByteOrder (ofBE)

structure SignerSetup (fast : Bool) (os : SignImage.X86_64.System) (base : BitVec 64) (a : Authority) (s : Cpu) : Prop where
  read : SeedRead fast os base a s
  apart : TableApart (s.regs.get .rsp) (primePool base)
  literals : SourceTable (byteView s.mem) (primePool base)
  permitted : SourceReads a (primePool base)
  publish : PublishAccess base a s
  exitTarget : canonical (base + 0x7b6#64) = true
  retry : canonical (base + 0x3ab#64) = true

variable {fast os base a } {s t : Cpu}

theorem Front.accepted (h : Front fast os base a s) (setup : SignerSetup fast os base a (tested s))
    (good : valid (inputValue s) = true) :
    ∃ d e, Accepted fast os base a s d e := by
  obtain ⟨d,e,input⟩ := SigningInputs.of_valid (key := entryKey s) (entryHash s) good
  have b := decision h.entry
  have pc : (tested s).rip = base + 117#64 := by rw [b.pc,good];rfl
  have pool := h.entry.pool
  refine ⟨d,e,h,⟨setup.read.context,input,b.value.trans input.secret.symm,h.entry.key_before,
    h.entry.hash_before h.layout,setup.read.inputs,pc,pool,setup.apart,setup.literals,
    setup.read.grants pc pool setup.permitted,setup.retry,setup.exitTarget⟩,setup.publish⟩

theorem Front.execute_pair {other} (h : Front fast os base a s) (g : Front fast os base other t)
    (left : SignerSetup fast os base a (tested s)) (right : SignerSetup fast os base other (tested t))
    (same : PublicCall s t) :
    ∃ u v ev, SignPath fast os base a s ev u ∧ SignPath fast os base other t ev v ∧ SignResult s u ∧ SignResult t v :=
  h.paired g (h.accepted left) (g.accepted right) same

end Crypto.Secp256k1.Sign.X86_64
