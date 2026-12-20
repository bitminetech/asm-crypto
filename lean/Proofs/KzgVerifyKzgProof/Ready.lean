import Proofs.KzgVerifyKzgProof.Step

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyKzgProof

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Within Unchanged flip)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsCoreVerifyPoint (Child)
open Crypto.HMACSHA256 (stackRegion disjoint_subsets)
open Crypto.Kzg.VerifyImpl (Slot)
open EthLib.Cryptography.Bls (Fp G1 G2 Fr)
open EthLib.Cryptography.Kzg (validateKzgG1Point bytesToBlsField)
variable {l : Layout} {v : Input} {k child : Stack} {m n u : Arm64.Memory}
  {a : Slot} {d : Nat} {c p : G1 Fp} {z y : Fr} {r : Address}

variable {i : Phase}

def Commitment (l : Layout) (v : Input) (m : Arm64.Memory) :=
  ∃ c, validateKzgG1Point v.commitment = .ok c ∧ VerifyImpl.Holds m l.worker.area c

def Z (l : Layout) (v : Input) (m : Arm64.Memory) :=
  ∃ z, bytesToBlsField v.z = .ok z ∧ VerifyImpl.ScalarAt m l.worker.z z

def Y (l : Layout) (v : Input) (m : Arm64.Memory) :=
  ∃ y, bytesToBlsField v.y = .ok y ∧ VerifyImpl.ScalarAt m l.worker.y y

def Proof (l : Layout) (v : Input) (m : Arm64.Memory) :=
  ∃ p, validateKzgG1Point v.proof = .ok p ∧ VerifyImpl.Holds m l.worker.proof p

def Ready (l : Layout) (v : Input) (m : Arm64.Memory) : Phase → Prop
  | .commitment => True
  | .z => Commitment l v m
  | .y => Commitment l v m ∧ Z l v m
  | .proof => Commitment l v m ∧ Z l v m ∧ Y l v m
  | .verify => Commitment l v m ∧ Z l v m ∧ Y l v m ∧ Proof l v m

theorem Ready.operands (h : Ready l v m .verify) (data : Data l v m) :
    ∃ c z y p, validateKzgG1Point v.commitment = .ok c ∧ bytesToBlsField v.z = .ok z ∧
      bytesToBlsField v.y = .ok y ∧ validateKzgG1Point v.proof = .ok p ∧
      VerifyImpl.Operands l.worker m (check v c z y p) := by
  obtain ⟨⟨c,hc,cm⟩,⟨z,hz,zm⟩,⟨y,hy,ym⟩,⟨p,hp,pm⟩⟩ := h
  exact ⟨c,z,y,p,hc,hz,hy,hp,
    data.setup,cm,pm,zm,ym,data.curve,point_curve hc,point_curve hp⟩

theorem Commitment.keep (h : Commitment l v m) (valid : l.worker.Valid)
    (eq : VerifyImpl.Update l.worker k a m n) (ne : a ≠ .commitment) : Commitment l v n := by
  obtain ⟨c,hc,cm⟩ := h
  exact ⟨c,hc,eq.g1 valid .commitment ne (by decide) cm⟩

theorem Z.keep (h : Z l v m) (valid : l.worker.Valid)
    (eq : VerifyImpl.Update l.worker k a m n) (ne : a ≠ .z) : Z l v n := by
  obtain ⟨z,hz,zm⟩ := h
  exact ⟨z,hz,zm.keep (valid.extent .z) (eq.unchanged (b := .z) ne)⟩

theorem Y.keep (h : Y l v m) (valid : l.worker.Valid)
    (eq : VerifyImpl.Update l.worker k a m n) (ne : a ≠ .y) : Y l v n := by
  obtain ⟨y,hy,ym⟩ := h
  exact ⟨y,hy,ym.keep (valid.extent .y) (eq.unchanged (b := .y) ne)⟩

theorem Proof.keep (h : Proof l v m) (valid : l.worker.Valid)
    (eq : VerifyImpl.Update l.worker k a m n) (ne : a ≠ .proof) : Proof l v n := by
  obtain ⟨p,hp,pm⟩ := h
  exact ⟨p,hp,eq.g1 valid .proof ne (by decide) pm⟩

theorem Ready.keep (h : Ready l v m i) (valid : l.worker.Valid)
    (eq : VerifyImpl.Update l.worker k i.slot m n) : Ready l v n i := by
  cases i with
  | commitment => trivial
  | z => exact Commitment.keep h valid eq (by decide)
  | y =>
    obtain ⟨c,z⟩ := h
    exact ⟨c.keep valid eq (by decide),z.keep valid eq (by decide)⟩
  | proof =>
    obtain ⟨c,z,y⟩ := h
    exact ⟨c.keep valid eq (by decide),z.keep valid eq (by decide),y.keep valid eq (by decide)⟩
  | verify =>
    obtain ⟨c,z,y,p⟩ := h
    exact ⟨c.keep valid eq (by decide),z.keep valid eq (by decide),y.keep valid eq (by decide),
      p.keep valid eq (by decide)⟩

theorem Parsed.advance (run : Parsed l v n r i) (room : required ≤ v.capacity)
    (old : Ready l v n i) (trail : Trail l v k m n) :
    (r = 0 ∧ Ready l v n i.next) ∨ (r ≠ 0 ∧ Answer l v k m n i.failure) := by
  cases i with
  | commitment =>
    rcases PointResult.outcome run with ⟨q,h,ok,val⟩ | ⟨e,bad,code⟩
    · exact .inl ⟨ok,q,h,val⟩
    · exact .inr ⟨by rw [code];decide,trail.bad_commitment room bad⟩
  | z =>
    rcases ScalarResult.outcome run with ⟨x,h,ok,val⟩ | ⟨bad,code⟩
    · exact .inl ⟨ok,old,x,h,val⟩
    · obtain ⟨c,hc,_⟩ := old
      exact .inr ⟨by rw [code];decide,trail.bad_z room hc bad⟩
  | y =>
    obtain ⟨cm,zm⟩ := old
    rcases ScalarResult.outcome run with ⟨x,h,ok,val⟩ | ⟨bad,code⟩
    · exact .inl ⟨ok,cm,zm,x,h,val⟩
    · obtain ⟨c,hc,_⟩ := cm
      obtain ⟨z,hz,_⟩ := zm
      exact .inr ⟨by rw [code];decide,trail.bad_y room hc hz bad⟩
  | proof =>
    obtain ⟨cm,zm,ym⟩ := old
    rcases PointResult.outcome run with ⟨q,h,ok,val⟩ | ⟨e,bad,code⟩
    · exact .inl ⟨ok,cm,zm,ym,q,h,val⟩
    · obtain ⟨c,hc,_⟩ := cm
      obtain ⟨z,hz,_⟩ := zm
      obtain ⟨y,hy,_⟩ := ym
      exact .inr ⟨by rw [code];decide,trail.bad_proof room hc hz hy bad⟩
  | verify => exact False.elim run

#print axioms Ready.operands
#print axioms Commitment.keep
#print axioms Z.keep
#print axioms Y.keep
#print axioms Proof.keep
#print axioms Ready.keep
#print axioms Parsed.advance

end Crypto.Kzg.VerifyKzgProof
