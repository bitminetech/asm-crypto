import Proofs.P256Sign.RISCVStartUp
import Proofs.P256Sign.RISCVReturn
import Proofs.P256Sign.OutputArea

namespace Crypto.P256.Sign.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.P256.ModAdd (Words)
open Crypto.Baseline (Authority)
open EthLib.Cryptography.Secp256r1 (Fn)

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
attribute [local irreducible] macEntry scheduled launchEvents nonceValue
open EthLib.Cryptography.Rfc6979 (NonceState nonceNext nonceReject nonceSeed)
attribute [local irreducible] EthLib.Cryptography.Hash.Hmac.hmac EthLib.Cryptography.Hash.Hmac.hmac32
attribute [local irreducible] draw Slots.merge operand nonceNext nonceReject
attribute [local irreducible] runOps observations advance loop reference
open Crypto.RISCV64 (Access)

structure PublishAccess (base : BitVec 64) (s : CPU) : Prop where
  area : OutputArea (s.reg 2) (s.reg 19) 992
  write : ∀ i : Fin 64, s.mem.canWrite ((s.reg 19) + BitVec.ofNat 64 i.val) 1 = true

variable {base d e z} {s t : CPU}

theorem PublishAccess.exit_grants (p : PublishAccess base s) (h : LoopResult base s t d e z) :
    ExitAccess t := by
  have c := h.active.context.scalar
  refine ⟨c.read_slot 128 (by decide) (by decide),c.read_slot 160 (by decide) (by decide),
    c.read_pool,?_⟩
  · intro j
    rw [h.held.output]
    have access := p.write j
    rw [← p.area.write h.stable j.val 1 (by omega)] at access
    simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using access

theorem PublishAccess.exit (p : PublishAccess base s) (h : LoopResult base s t d e z) :
    AtExit z t ∧ ExitAccess t := by
  have c := h.active.context.scalar
  refine ⟨⟨h.slots.bounded,h.winner,h.slots.x,h.slots.s,c.order_words,?_⟩,p.exit_grants h⟩
  rw [slot,h.held.stack,h.held.output]; exact p.area.apart 160 (by decide)

end Crypto.P256.Sign.RISCV64
