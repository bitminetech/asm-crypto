import Proofs.KzgVerifyImpl.Decision
import Proofs.BlsPairingCheck.Access
import Proofs.KzgVerifyBlobKzgProofBatch.PacketTail

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.Differences

open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages.Workspace (slot Ready Usable)
open Crypto.Kzg.BatchInverse (residue scalar_same)
open Crypto.Kzg.FrInverse (encode encodeValue)
open Crypto.Kzg.FrSub (ScalarBytes)
open Transcript (randomSlot randomValue Randomized Writes)
open EthLib.Base.ByteOrder (toLE)
open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Kzg (computePowers size_computePowers)

open EthLib.Cryptography.Bls (G1)
open Crypto.Kzg.G1Fft (HasPoint pointSlot same_point)
open Crypto.Kzg.BatchImages.Workspace (blobMsm blobData)
open Weights (Weighted Output Inputs Powers Header)

open Crypto.Kzg.VerifyImpl (same_twist)
open Crypto.BlsPairingCheck (readPair borrowed written)
open EthLib.Cryptography.Kzg (TrustedSetup)

variable {r k : Region} {cfg : TrustedSetup} {a : Batch} {m t : Arm64.Memory} {n cap : Nat}
    {out p : Address}

theorem NativePacket.same (h : NativePacket p m cfg a) (g : NativePacket p t cfg a) :
    packet p m = packet p t := by
  have first : p+8#64+144#64 = p+152#64 := by rw [BitVec.add_assoc];rfl
  have second : p+440#64+144#64 = p+584#64 := by rw [BitVec.add_assoc];rfl
  simp only [packet,readPair,first,second,h.first.same g.first,h.second.same g.second,
    same_twist h.neg g.neg,same_twist h.generator g.generator]

theorem NativePacket.move (h : NativePacket (pairs r) m cfg a) (ready : Ready r cap n)
    (keep : ∀ q, r.Contains q → t.cells q = m.cells q) : NativePacket (pairs r) t cfg a := by
  have room := ready.space
  have frame := Leading.all (x := 525800) ready (by omega) keep
  obtain ⟨count,one,neg,two,gen⟩ := h
  refine ⟨frame.count ready (by decide) count,?_,?_,?_,?_⟩
  · rw [addr r 8 144] at one ⊢
    exact frame.holds ready (y := 524936) (by decide) (by decide) (by omega) one
  · rw [addr r 152 288] at neg ⊢
    exact neg.preserve (ready.usable 525080 288 (by decide) (by omega)).valid
      (frame 525080 288 (by decide) (by decide))
  · rw [addr r 440 144] at two ⊢
    exact frame.holds ready (y := 525368) (by decide) (by decide) (by omega) two
  · rw [addr r 584 288] at gen ⊢
    exact gen.preserve (ready.usable 525512 288 (by decide) (by omega)).valid
      (frame 525512 288 (by decide) (by decide))

structure Space (r : Region) (out : Address) (k : Region) (rd wr : Address → Prop) : Prop where
  valid : (⟨out,8⟩ : Region).Valid
  aligned : out.toNat % 8 = 0
  separate : r.Disjoint ⟨out,8⟩
  stack : k.Valid
  away : k.Disjoint r
  free : k.Disjoint ⟨out,8⟩
  reads : ∀ p, borrowed (layout r out) k p → rd p
  writes : ∀ p, written (layout r out) k p → wr p

theorem Space.access {rd wr : Address → Prop} (h : Space r out k rd wr)
    (ready : Ready r cap n) : BlsPairingCheck.Access (layout r out) k rd wr :=
  ⟨pairing_frame ready h.valid h.aligned h.separate h.stack h.away h.free,h.reads,h.writes⟩

#print axioms NativePacket.same
#print axioms NativePacket.move
#print axioms Space.access

end Crypto.Kzg.VerifyBlobKzgProofBatch.Differences
