import Proofs.KzgVerifyBlobKzgProofBatch.DifferenceStep
import Proofs.BlsSkToPk.Memory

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

open Crypto.BlsFp12Conjugate (copiedRegion copied_outside slice_valid slice_inside)
open Crypto.BlsSkToPk (Literals install installed)

variable {v : Input} {r : Region} {a : Batch} {i : Nat} {m t : Arm64.Memory}
    {x : Values} {xy one : Address}

theorem install_frame {p : Address} (valid : (⟨p,144⟩ : Region).Valid)
    (q : Address) (away : ¬(⟨p,144⟩ : Region).Contains q) :
    (install m p xy one).cells q = m.cells q := by
  have front : (copiedRegion p 12).Valid := by
    have h := slice_valid _ 0 96 valid (by change _ ≤ 144;decide) (by decide)
    simpa [copiedRegion,Crypto.BlsFp12Conjugate.slice] using h
  have back : (copiedRegion (p+96#64) 6).Valid :=
    slice_valid _ 96 48 valid (by change _ ≤ 144;decide) (by decide)
  refine (copied_outside _ _ one _ back q ?_).trans (copied_outside m _ xy _ front q ?_)
  · intro hit
    exact away (slice_inside _ 96 48 valid (by change _ ≤ 144;decide) (by decide) q hit)
  · intro hit
    apply away
    refine ⟨hit.1,?_⟩
    change q.toNat < p.toNat + 144
    change _ ∧ q.toNat < p.toNat + 96 at hit
    omega

structure Generator (r : Region) (m t : Arm64.Memory) : Prop where
  point : HasPoint t (tmp r) G1.generator
  keep : ∀ q, ¬(tmp r).Contains q → t.cells q = m.cells q

theorem Generator.of_install {n cap : Nat} (ready : Ready r cap n)
    (literal : Literals m xy one) (valid : (⟨one,48⟩ : Region).Valid)
    (apart : (tmp r).Disjoint ⟨one,48⟩)
    (eq : t = install m (tmp r).base xy one) : Generator r m t := by
  subst t
  have ok := ready.usable 524784 144 (by decide) (by have := ready.space;omega)
  exact ⟨HasPoint.from_value (installed ok.valid valid apart literal) (.inr BlsSkToPk.generator_curve),
    install_frame (p := (tmp r).base) (m := m) (xy := xy) (one := one) ok.valid⟩

theorem Generator.result (h : Generator r m t) (ready : Ready r v.capacity v.blobs.size)
    (before : Current v r m a i x) (input : residue m (scalar r).base = (-x.y).val) :
    Current v r t a i x ∧ residue t (scalar r).base = (-x.y).val ∧ HasPoint t (tmp r) G1.generator := by
  have room := ready.space
  have ok := ready.usable 524320 32 (by decide) (by omega)
  have sep : (scalar r).Disjoint (tmp r) :=
    ready.separate (a := 524320) (al := 32) (b := 524784) (bl := 144) (by decide) (by omega)
  exact ⟨before.keep ready (Frame.from_write (x := 524784) (len := 144) ready before.bound
    (by omega) (.inr (.inl (by decide))) (fun q _ => h.keep q)),
    (scalar_same ok.valid rfl (fun q hit => h.keep q (fun bad => sep q ⟨hit,bad⟩))).trans input,h.point⟩

#print axioms install_frame
#print axioms Generator.of_install
#print axioms Generator.result

end Crypto.Kzg.VerifyBlobKzgProofBatch.Differences
