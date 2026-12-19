import Proofs.KzgTrustedSetupOfBytes.Decode

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.TrustedSetupOfBytes

open EthLib.Cryptography.Kzg (TrustedSetup KzgError)
open EthLib.Cryptography.Kzg.Constants (KZG_SETUP_G2_LENGTH FIELD_ELEMENTS_PER_BLOB)
open EthLib.Cryptography.Bls (G1 Fp G2)
open Crypto.KzgBitReversal (reversed reference_eq_ethlib)

structure Points where
  lagrange : Fin 4096 → G1 Fp
  monomial : Fin 4096 → G1 Fp
  second : Fin 65 → G2

def pack (a b : Array (G1 Fp)) (c : Array G2) (h : a.size = FIELD_ELEMENTS_PER_BLOB)
    (j : b.size = FIELD_ELEMENTS_PER_BLOB) (k : c.size = KZG_SETUP_G2_LENGTH) : TrustedSetup :=
  ⟨⟨EthLib.Cryptography.Kzg.BitReversal.bitReversalPermutation a,(Array.size_ofFn ..).trans h⟩,
    ⟨b,j⟩,⟨c,k⟩⟩

def Points.setup (p : Points) : TrustedSetup :=
  pack (Array.ofFn p.lagrange) (Array.ofFn p.monomial) (Array.ofFn p.second)
    (Array.size_ofFn ..) (Array.size_ofFn ..) (Array.size_ofFn ..)

structure Decoded (v : Input) (p : Points) : Prop where
  sized : Sized v
  lagrange : ∀ i : Fin 4096, G1.uncompress (block 48 v.lagrange i.val) = .ok (p.lagrange i)
  monomial : ∀ i : Fin 4096, G1.uncompress (block 48 v.monomial i.val) = .ok (p.monomial i)
  second : ∀ i : Fin 65, G2.uncompress (block 96 v.second i.val) = .ok (p.second i)

theorem g1_mapped (b : ByteArray) (p : Fin 4096 → G1 Fp)
    (h : ∀ i : Fin 4096, G1.uncompress (block 48 b i.val) = .ok (p i)) :
    (blocks 4096 48 b).mapM TrustedSetup.decodeG1 = .ok (Array.ofFn p) := by
  unfold blocks
  refine mapped _ _ _ ?_
  intro i
  rw [decode_g1,h]
  rfl

theorem g2_mapped (b : ByteArray) (p : Fin 65 → G2)
    (h : ∀ i : Fin 65, G2.uncompress (block 96 b i.val) = .ok (p i)) :
    (blocks 65 96 b).mapM TrustedSetup.decodeG2 = .ok (Array.ofFn p) := by
  unfold blocks
  refine mapped _ _ _ ?_
  intro i
  rw [decode_g2,h]
  rfl


variable {v : Input} {p : Points}

def assemble (x y : Except KzgError (Array (G1 Fp))) (z : Except KzgError (Array G2)) :
    Except KzgError TrustedSetup := do
  let a ← x
  let b ← y
  let c ← z
  if h : a.size = FIELD_ELEMENTS_PER_BLOB then
    if j : b.size = FIELD_ELEMENTS_PER_BLOB then
      if k : c.size = KZG_SETUP_G2_LENGTH then
        return ⟨⟨EthLib.Cryptography.Kzg.BitReversal.bitReversalPermutation a,(Array.size_ofFn ..).trans h⟩,
          ⟨b,j⟩,⟨c,k⟩⟩
  throw .invalidTrustedSetup

theorem split_decode (h : Sized v) :
    reference v = assemble ((blocks 4096 48 v.lagrange).mapM TrustedSetup.decodeG1)
      ((blocks 4096 48 v.monomial).mapM TrustedSetup.decodeG1)
      ((blocks 65 96 v.second).mapM TrustedSetup.decodeG2) := by
  rw [reference,if_pos h]
  rfl

theorem assemble_ok {x y : Except KzgError (Array (G1 Fp))} {z : Except KzgError (Array G2)}
    {st : TrustedSetup} (ok : assemble x y z = .ok st) :
    ∃ xs ys zs, x = .ok xs ∧ y = .ok ys ∧ z = .ok zs := by
  cases x <;> cases y <;> cases z <;> first | exact ⟨_,_,_,rfl,rfl,rfl⟩ | cases ok

attribute [local irreducible] blocks assemble

theorem assemble_points {a b : Array (G1 Fp)} {c : Array G2}
    (h : a.size = FIELD_ELEMENTS_PER_BLOB) (j : b.size = FIELD_ELEMENTS_PER_BLOB)
    (k : c.size = KZG_SETUP_G2_LENGTH) :
    assemble (.ok a) (.ok b) (.ok c) = .ok (pack a b c h j k) := by
  unfold assemble
  simp only [bind,Except.bind,dif_pos h,dif_pos j,dif_pos k]
  rfl

attribute [local irreducible] pack

theorem Decoded.success (h : Decoded v p) : reference v = .ok p.setup := by
  rw [split_decode h.sized,g1_mapped _ _ h.lagrange,g1_mapped _ _ h.monomial,g2_mapped _ _ h.second]
  exact assemble_points (Array.size_ofFn ..) (Array.size_ofFn ..) (Array.size_ofFn ..)

#print axioms g1_mapped
#print axioms g2_mapped
#print axioms split_decode
#print axioms assemble_ok
#print axioms assemble_points
#print axioms Decoded.success

end Crypto.Kzg.TrustedSetupOfBytes
