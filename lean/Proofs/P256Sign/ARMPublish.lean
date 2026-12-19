import Proofs.P256Sign.ARMStartUp
import Proofs.P256Sign.ARMReturn
import Proofs.P256Sign.OutputArea

namespace Crypto.P256.Sign.ARM64
open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open ECDH.ARM64 (Reads)
open Crypto.P256.ModAdd.ARM64 (WriteBlock)
open Crypto.P256.ModAdd (Words)
open Crypto.Baseline (Authority)
open EthLib.Cryptography.Secp256r1 (Fn)

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
attribute [local irreducible] macEntry scheduled launchEvents nonceValue
open EthLib.Cryptography.Rfc6979 (NonceState nonceNext nonceReject nonceSeed)
attribute [local irreducible] EthLib.Cryptography.Hash.Hmac.hmac EthLib.Cryptography.Hash.Hmac.hmac32
attribute [local irreducible] draw Slots.merge operand nonceNext nonceReject
attribute [local irreducible] runDecoded decodedEvents advance loop reference

structure PublishAccess (s : State) : Prop where
  area : OutputArea (s.sp) (s.readReg64 .x21) 928
  pool : Clear (s.readReg64 .x26) (s.readReg64 .x21)
  output : Crypto.P256.PointLoad.ARM64.Writable s.mem ⟨(s.readReg64 .x21),64⟩

variable {fast os base a d e z} {s t : State}

theorem PublishAccess.transfer (p : PublishAccess s) (h : LoopResult fast os base a s t d e z) :
    Crypto.P256.PointLoad.ARM64.Writable t.mem ⟨(s.readReg64 .x21),64⟩ := by
  refine ⟨p.output.valid,?_⟩
  intro q hq
  rw [Crypto.ARM64.Imported.canWrite_cells_eq _ s.mem q 1]
  · exact p.output.write q hq
  intro j hj
  have : j = 0 := by omega
  subst j
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero]
  apply p.area.unchanged h.stable
  simp only [Region.Contains] at hq
  bv_omega

theorem PublishAccess.exit (p : PublishAccess s) (h : LoopResult fast os base a s t d e z) :
    AtExit z t := by
  have c := h.active.context.scalar
  have wr := p.transfer h
  refine ⟨h.slots.bounded,h.winner,h.slots.x,h.slots.s,
    ⟨⟨h.active.live,c.read_pool,c.order_words⟩,c.read_slot 160 (by decide),?_,?_,?_,?_⟩,c.read_slot 128 (by decide)⟩
  · change WriteBlock t.mem (t.readReg64 .x21)
    rw [h.held.output]
    have b := Crypto.Secp256k1.ModPow.ARM64.writable_block _ _ 0 wr.valid wr.write (by decide : 32 ≤ 64)
    simpa only [BitVec.add_zero] using b
  · change WriteBlock t.mem ((t.readReg64 .x21) + 32#64)
    rw [h.held.output]
    exact Crypto.Secp256k1.ModPow.ARM64.writable_block _ _ 32 wr.valid wr.write (Nat.le_refl 64)
  · rw [slot,h.held.stack,h.held.output]; exact p.area.apart 160 (by decide)
  · rw [loadAt,h.held.pool,h.held.output]; exact p.pool

end Crypto.P256.Sign.ARM64
