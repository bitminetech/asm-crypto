import Proofs.KzgVerifyCellKzgProofBatch.Layout
import Proofs.KzgVerifyCellKzgProofBatch.Outcome
import Proofs.KzgVerifyBlobKzgProofBatch.Packet
import Proofs.KzgVerifyImpl.Decision

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch

open Crypto.Baseline (Address Region)
open Crypto.BlsPairingCheck (Pair readPair)
open BatchImages.Workspace (slot)
open EthLib.Cryptography.Bls (G1)
open VerifyBlobKzgProofBatch (packet)
open VerifyImpl (same_twist)
open EthLib.Cryptography.Kzg (KZGCommitment KZGProof CosetEvals)
variable {r stack : Region} {out : Address} {capacity n : Nat} {m t : Arm64.Memory}
  {v : Input} {a : Values} {cs : Array KZGCommitment} {ps : Array KZGProof} {es : Array CosetEvals}

def pairingLayout (r : Region) (out : Address) : BlsPairingCheck.Layout :=
  ⟨(slot r 268992 872).base,(slot r 269864 4608).base,out,2⟩

theorem pairing_frame (h : BatchImages.Workspace.Ready r capacity n)
    (valid : (⟨out,8⟩ : Region).Valid) (aligned : out.toNat % 8 = 0)
    (separate : r.Disjoint ⟨out,8⟩) (hs : stack.Valid) (hr : stack.Disjoint r)
    (ho : stack.Disjoint ⟨out,8⟩) : BlsPairingCheck.Frame (pairingLayout r out) stack := by
  have room := h.space
  have pairs := h.usable 268992 872 (by decide) (by omega)
  have work := h.usable 269864 4608 (by decide) (by omega)
  exact ⟨pairs.valid,work.valid,valid,hs,
    h.separate (a := 268992) (al := 872) (b := 269864) (bl := 4608) (by decide) (by omega),
    fun p hit => separate p ⟨pairs.inside p hit.1,hit.2⟩,
    fun p hit => separate p ⟨work.inside p hit.2,hit.1⟩,
    fun p hit => hr p ⟨hit.1,pairs.inside p hit.2⟩,
    fun p hit => hr p ⟨hit.1,work.inside p hit.2⟩,
    ho,pairs.aligned,work.aligned,aligned⟩

structure Packet (p : Address) (m : Arm64.Memory) (v : Input) (a : Values) : Prop where
  count : m.read64 p = 2#64
  first : VerifyImpl.Holds m (p+8#64) (a.term v .proofs)
  power : BlsG2Mul.Holds m (p+152#64) v.setup.g2Monomial[64]
  second : VerifyImpl.Holds m (p+440#64) (a.right v)
  neg : BlsG2Mul.Holds m (p+584#64) (G1.neg v.setup.g2Monomial[0])

theorem Packet.inputs (h : Packet (pairingLayout r out).pairs m v a) :
    BlsPairingCheck.Input (pairingLayout r out) m (packet (pairingLayout r out).pairs m) := by
  refine ⟨rfl,h.count,?_⟩
  intro i hi
  change i < 2 at hi
  have idx : i = 0 ∨ i = 1 := by omega
  rcases idx with rfl|rfl
  · change _ = readPair m ((pairingLayout r out).pairs+8#64) ∧
      (readPair m ((pairingLayout r out).pairs+8#64)).Valid
    refine ⟨rfl,h.first.canonical,?_⟩
    rw [readPair,BitVec.add_assoc]
    exact BlsHashToG2.canonical_point h.power.canonical
  · change _ = readPair m ((pairingLayout r out).pairs+440#64) ∧
      (readPair m ((pairingLayout r out).pairs+440#64)).Valid
    refine ⟨rfl,h.second.canonical,?_⟩
    rw [readPair,BitVec.add_assoc]
    exact BlsHashToG2.canonical_point h.neg.canonical

theorem Packet.verdict_eq {p : Address} (h : Packet p m v a) :
    BlsPairingCheck.reference (packet p m) = a.verdict v := by
  have fst : (readPair m (p+8#64)).decode = (a.term v .proofs,v.setup.g2Monomial[64]) := by
    rw [Pair.decode,readPair,BitVec.add_assoc]
    exact Prod.ext h.first.decode h.power.decode_eq
  have snd : (readPair m (p+440#64)).decode =
      (a.right v,G1.neg v.setup.g2Monomial[0]) := by
    rw [Pair.decode,readPair,BitVec.add_assoc]
    exact Prod.ext h.second.decode h.neg.decode_eq
  rw [BlsPairingCheck.reference,packet,List.map_cons,List.map_cons,fst,snd]
  rfl

theorem Packet.same {p : Address} (h : Packet p m v a) (g : Packet p t v a) :
    packet p m = packet p t := by
  have first : p+8#64+144#64 = p+152#64 := by rw [BitVec.add_assoc];rfl
  have second : p+440#64+144#64 = p+584#64 := by rw [BitVec.add_assoc];rfl
  simp only [packet,readPair,first,second,h.first.same g.first,h.second.same g.second,
    same_twist h.power g.power,same_twist h.neg g.neg]

theorem Packet.answer {p : Address} (checked : Values.Valid v cs es ps a)
    (h : Packet p m v a) (written : t.read64 out =
      if BlsPairingCheck.reference (packet p m) then 1 else 0) :
    ∃ b, reference v = (0,some b) ∧ t.read64 out = if b then 1 else 0 := by
  rw [h.verdict_eq] at written
  exact ⟨_,checked.reference,written⟩

#print axioms pairing_frame
#print axioms Packet.inputs
#print axioms Packet.verdict_eq
#print axioms Packet.same
#print axioms Packet.answer
end Crypto.Kzg.VerifyCellKzgProofBatch
