import Proofs.Secp256k1Sign.X86StartUp
import Proofs.Secp256k1Sign.X86Return
import Proofs.Secp256k1Sign.OutputArea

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
attribute [local irreducible] runOps parentTrace advance loop reference

structure PublishAccess (base : BitVec 64) (a : Authority) (s : Cpu) : Prop where
  area : OutputArea (s.regs.get .rsp) (s.regs.get .r14) 920
  pool : Clear (s.regs.get .r15) (s.regs.get .r14)
  first : Allowed a true (s.regs.get .r14)
  last : Allowed a true ((s.regs.get .r14) + 32#64)
  target : canonical (base + 0x8bb#64) = true

variable {fast os base a d e z} {s t : Cpu}

theorem PublishAccess.exit (p : PublishAccess base a s) (h : LoopResult fast os base a s t d e z) :
    AtExit z t ∧ ExitAccess a t := by
  have c := h.active.context.scalar
  refine ⟨⟨h.slots.bounded,h.winner,?_,?_,⟨h.active.live,c.order_words,?_,?_⟩,?_⟩,
    c.read_slot 128 (by decide),c.read_slot 160 (by decide),c.read_pool,?_,?_⟩
  · exact h.slots.x
  · exact h.slots.s
  · rw [slot,h.held.stack,h.held.output]; exact p.area.apart 160 (by decide)
  · rw [h.held.pool,h.held.output]; exact p.pool
  · rw [h.pc,BitVec.add_assoc]; exact p.target
  · rw [h.held.output]; exact p.first
  · rw [h.held.output]; exact p.last

end Crypto.Secp256k1.Sign.X86_64
