import Proofs.KzgVerifyBlobKzgProofBatch.Linear
import Proofs.KzgVerifyBlobKzgProofBatch.Validation
import Proofs.KzgVerifyImpl.Packet

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch

open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages.Workspace (Ready slot)
open Crypto.BlsPairingCheck (Pair readPair)
open EthLib.Cryptography.Bls (Fr G1 G2)
open EthLib.Cryptography.Kzg (TrustedSetup computePowers size_computePowers)

def terms (l : Linear) : Batch → Array Point × Array Fr :=
  fun (cs,cg,zs,ys,ps,pg) =>
    let r := Fr.hashToBlsField (Challenge.transcript cs zs ys ps)
    let powers := computePowers r cs.size
    match l with
    | .proofs => (pg,powers)
    | .products => (pg,Array.zipWith (· * ·) zs powers)
    | .differences =>
      (Array.zipWith (fun c y => G1.add c (G1.mul G1.generator (-y))) cg ys,powers)

def sum (l : Linear) (a : Batch) := combine (terms l a).1 (terms l a).2

variable {r stack : Region} {out : Address} {capacity n : Nat} {m t : Arm64.Memory}
  {v : Input} {a : Batch} {setup : TrustedSetup}

theorem terms_size (l : Linear) (ok : Aligned n a) :
    (terms l a).1.size = n ∧ (terms l a).2.size = n := by
  rcases a with ⟨cs,cg,zs,ys,ps,pg⟩
  obtain ⟨hc,hg,hz,hy,_,hp⟩ := ok
  cases l <;> simp [terms,hc,hg,hz,hy,hp,size_computePowers]

theorem linear_result {l : Linear} {status : Address}
    (h : Linear.Stored l r n m (terms l a).1 (terms l a).2)
    (done : (l.request r n).Result m t status) :
    status = 0 ∧ G1Fft.HasPoint t (slot r l.result 144) (sum l a) :=
  h.result done

def layout (r : Region) (out : Address) : BlsPairingCheck.Layout :=
  ⟨(slot r 524928 872).base,(slot r 525800 4608).base,out,2⟩

theorem pairing_frame (h : Ready r capacity n)
    (valid : (⟨out,8⟩ : Region).Valid) (aligned : out.toNat % 8 = 0)
    (separate : r.Disjoint ⟨out,8⟩) (hs : stack.Valid) (hr : stack.Disjoint r)
    (ho : stack.Disjoint ⟨out,8⟩) : BlsPairingCheck.Frame (layout r out) stack := by
  have room := h.space
  have pairs := h.usable 524928 872 (by decide) (by omega)
  have work := h.usable 525800 4608 (by decide) (by omega)
  exact ⟨pairs.valid,work.valid,valid,hs,
    h.separate (a := 524928) (al := 872) (b := 525800) (bl := 4608) (by decide) (by omega),
    fun p hit => separate p ⟨pairs.inside p hit.1,hit.2⟩,
    fun p hit => separate p ⟨work.inside p hit.2,hit.1⟩,
    fun p hit => hr p ⟨hit.1,pairs.inside p hit.2⟩,
    fun p hit => hr p ⟨hit.1,work.inside p hit.2⟩,
    ho,pairs.aligned,work.aligned,aligned⟩

def packet (p : Address) (m : Arm64.Memory) : List Pair :=
  [readPair m (p+8#64),readPair m (p+440#64)]

/-- The two G1 coordinates are the actual Jacobian results, including
infinity. No normalization or affine equality is assumed. -/
structure Packet (p : Address) (m : Arm64.Memory) (setup : TrustedSetup) (a : Batch) : Prop where
  count : m.read64 p = 2#64
  first : VerifyImpl.Holds m (p+8#64) (sum .proofs a)
  neg : BlsG2Mul.Holds m (p+152#64) (G1.neg setup.g2Monomial[1])
  second : VerifyImpl.Holds m (p+440#64) (G1.add (sum .differences a) (sum .products a))
  generator : BlsG2Mul.Holds m (p+584#64) G2.generator

theorem Packet.inputs (h : Packet (layout r out).pairs m setup a) :
    BlsPairingCheck.Input (layout r out) m (packet (layout r out).pairs m) := by
  refine ⟨rfl,h.count,?_⟩
  intro i hi
  change i < 2 at hi
  have idx : i = 0 ∨ i = 1 := by omega
  rcases idx with rfl|rfl
  · change _ = readPair m ((layout r out).pairs+8#64) ∧
      (readPair m ((layout r out).pairs+8#64)).Valid
    refine ⟨rfl,h.first.canonical,?_⟩
    rw [readPair,BitVec.add_assoc]
    exact BlsHashToG2.canonical_point h.neg.canonical
  · change _ = readPair m ((layout r out).pairs+440#64) ∧
      (readPair m ((layout r out).pairs+440#64)).Valid
    refine ⟨rfl,h.second.canonical,?_⟩
    rw [readPair,BitVec.add_assoc]
    exact BlsHashToG2.canonical_point h.generator.canonical

theorem Packet.verdict_eq {p : Address} (h : Packet p m setup a) :
    BlsPairingCheck.reference (packet p m) = verdict setup a := by
  have fst : (readPair m (p+8#64)).decode = (sum .proofs a,G1.neg setup.g2Monomial[1]) := by
    rw [Pair.decode,readPair,BitVec.add_assoc]
    exact Prod.ext h.first.decode h.neg.decode_eq
  have snd : (readPair m (p+440#64)).decode =
      (G1.add (sum .differences a) (sum .products a),G2.generator) := by
    rw [Pair.decode,readPair,BitVec.add_assoc]
    exact Prod.ext h.second.decode h.generator.decode_eq
  rw [BlsPairingCheck.reference,packet,List.map_cons,List.map_cons,fst,snd]
  rcases a with ⟨cs,cg,zs,ys,ps,pg⟩
  rfl

theorem Packet.answer (checked : Prefix v v.blobs.size a)
    (h : Packet (layout r out).pairs m v.setup a)
    (written : t.read64 out =
      if BlsPairingCheck.reference (packet (layout r out).pairs m) then 1 else 0) :
    ∃ b, reference v = (0,some b) ∧ t.read64 out = if b then 1 else 0 := by
  rw [h.verdict_eq] at written
  exact ⟨_,(checked.finished (Nat.le_refl _)).2,written⟩

#print axioms terms_size
#print axioms linear_result
#print axioms pairing_frame
#print axioms Packet.inputs
#print axioms Packet.verdict_eq
#print axioms Packet.answer
end Crypto.Kzg.VerifyBlobKzgProofBatch
