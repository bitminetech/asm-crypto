import Proofs.Secp256k1Sign.X86MacDirection
import Proofs.Secp256k1Sign.MacRight

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open ECDH.X86_64 (parentTrace DataGrants)
open Crypto.ChaCha20.X86_64 renaming execute → runOps

set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open Crypto.HMACSHA256.X86_64
open Crypto.X86_64 (byteView)

attribute [local irreducible] EthLib.Cryptography.Hash.Hmac.hmac EthLib.Cryptography.Hash.Hmac.hmac32


attribute [local irreducible] runOps parentTrace

variable {fast os base auth j s c events t}

theorem MacPath.retain (h : MacPath fast os base auth j s c events t)
    (hi : (s.regs.get .rsp).toNat + 1000 ≤ 2^64)
    {d e : Nat} (frame : SigningFrame (byteView s.mem) (s.regs.get .rsp) d e) :
    SigningFrame (byteView t.mem) (t.regs.get .rsp) d e := by
  rw [h.result.stack]
  exact h.result.effect.signing hi frame

theorem MacPath.step (h : MacPath fast os base auth j s c events t) {a}
    (before : SlotsAt (byteView s.mem) (s.regs.get .rsp) a) :
    SlotsAt (byteView t.mem) (t.regs.get .rsp) a := by
  rw [h.result.stack]
  exact h.result.effect.slots before

end Crypto.Secp256k1.Sign.X86_64
