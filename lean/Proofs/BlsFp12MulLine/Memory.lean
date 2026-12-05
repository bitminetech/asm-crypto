import Proofs.BlsFp12MulLine.Plan
import Proofs.BlsFp12Mul.Memory

namespace Crypto.BlsFp12MulLine

open Crypto.Baseline (Region)
open Crypto.BlsFp12Conjugate (slice_valid slice_inside slices_disjoint)
open Crypto.BlsFp6Neg (fp2Region fullRegion coefficientRegion readFp2 readFp6 fp2_bytes_agree coefficient_in_full)
open Crypto.BlsFp6Mul (toFp2 fromFp2 toFp6 fromFp6)
open Crypto.X25519.Add (Word)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open EthLib.Cryptography.Bls (Fp2 Fp6)

structure Layout where
  accumulator : Word
  line : Word
  scratch : Word
  child : Region

def Layout.stateRegion (l : Layout) : Region := ⟨l.accumulator, 576⟩
def Layout.lineRegion (l : Layout) : Region := ⟨l.line, 288⟩
def Layout.workRegion (l : Layout) : Region := ⟨l.scratch, 1344⟩

def Destination.base (l : Layout) : Destination → Word
  | .accumulator _ => l.accumulator
  | .scratch _ => l.scratch

def Operand.base (l : Layout) : Operand → Word
  | .writable slot => slot.base l
  | .line _ => l.line

def Operand.address (l : Layout) (o : Operand) : Word :=
  o.base l + BitVec.ofNat 64 o.offset

def Destination.address (l : Layout) (d : Destination) : Word := (Operand.writable d).address l

def Fp6Slot.address (l : Layout) (s : Fp6Slot) : Word := (s.operand 0).address l

structure Layout.Valid (l : Layout) : Prop where
  state : l.stateRegion.Valid
  line : l.lineRegion.Valid
  work : l.workRegion.Valid
  stateLine : l.stateRegion.Disjoint l.lineRegion
  stateWork : l.stateRegion.Disjoint l.workRegion
  lineWork : l.lineRegion.Disjoint l.workRegion
  childState : l.child.Disjoint l.stateRegion
  childLine : l.child.Disjoint l.lineRegion
  childWork : l.child.Disjoint l.workRegion

def Operand.cover (l : Layout) : Operand → Region
  | .writable (.accumulator _) => l.stateRegion
  | .writable (.scratch _) => l.workRegion
  | .line _ => l.lineRegion

theorem Operand.offset_fits (l : Layout) (a : Operand) : a.offset + 96 ≤ (a.cover l).bytes := by
  cases a with
  | line i => change 96 * i.val + 96 ≤ 288; omega
  | writable d =>
    cases d with
    | accumulator i => change 96 * i.val + 96 ≤ 576; omega
    | scratch i => change 96 * i.val + 96 ≤ 1344; omega

theorem Operand.cover_valid {l : Layout} (h : l.Valid) (a : Operand) : (a.cover l).Valid := by
  cases a with
  | line i => exact h.line
  | writable d =>
    cases d with
    | accumulator i => exact h.state
    | scratch i => exact h.work

theorem Operand.base_cover (l : Layout) (a : Operand) : a.base l = (a.cover l).base := by
  cases a with
  | line => rfl
  | writable d => cases d <;> rfl

theorem Operand.valid {l : Layout} (h : l.Valid) (a : Operand) : (fp2Region (a.address l)).Valid := by
  unfold Operand.address
  rw [a.base_cover l]
  exact slice_valid _ _ _ (a.cover_valid h) (a.offset_fits l) (by decide)

theorem Operand.inside {l : Layout} (h : l.Valid) (a : Operand) (p : Word) :
    (fp2Region (a.address l)).Contains p → (a.cover l).Contains p := by
  unfold Operand.address
  rw [a.base_cover l]
  exact slice_inside _ _ _ (a.cover_valid h) (a.offset_fits l) (by decide) p

theorem Operand.child_apart {l : Layout} (h : l.Valid) (a : Operand) :
    l.child.Disjoint (fp2Region (a.address l)) := by
  intro p ⟨insideChild, insideOperand⟩
  have covered := a.inside h p insideOperand
  cases a with
  | line i => exact h.childLine p ⟨insideChild, covered⟩
  | writable d =>
    cases d with
    | accumulator i => exact h.childState p ⟨insideChild, covered⟩
    | scratch i => exact h.childWork p ⟨insideChild, covered⟩

private theorem local_disjoint {base : Word} {size n : Nat} (h : (⟨base, size⟩ : Region).Valid)
    (i j : Fin n) (different : i ≠ j) (fits : 96 * n ≤ size) :
    (fp2Region (base + BitVec.ofNat 64 (96 * i.val))).Disjoint
      (fp2Region (base + BitVec.ofNat 64 (96 * j.val))) := by
  have diff : i.val ≠ j.val := fun h => different (Fin.ext h)
  have firstFits : 96 * i.val + 96 ≤ size := by omega
  have secondFits : 96 * j.val + 96 ≤ size := by omega
  rcases lt_or_gt_of_ne diff with forward | backward
  · exact slices_disjoint _ _ _ _ _ h (by omega) secondFits (by decide) (by decide)
  · intro p both
    exact slices_disjoint _ _ _ _ _ h (by omega) firstFits (by decide) (by decide) p both.symm

theorem Operand.disjoint {l : Layout} (h : l.Valid) (a b : Operand) (different : a ≠ b) :
    (fp2Region (a.address l)).Disjoint (fp2Region (b.address l)) := by
  intro p ⟨ha, hb⟩
  have aIn := a.inside h p ha
  have bIn := b.inside h p hb
  cases a with
  | line i =>
    cases b with
    | line j =>
      exact local_disjoint h.line i j (fun eq => different (congrArg Operand.line eq)) (by decide) p ⟨ha, hb⟩
    | writable d =>
      cases d with
      | accumulator => exact h.stateLine p ⟨bIn, aIn⟩
      | scratch => exact h.lineWork p ⟨aIn, bIn⟩
  | writable da =>
    cases b with
    | line j =>
      cases da with
      | accumulator => exact h.stateLine p ⟨aIn, bIn⟩
      | scratch => exact h.lineWork p ⟨bIn, aIn⟩
    | writable db =>
      cases da <;> cases db
      · exact local_disjoint h.state _ _ (fun h => different (congrArg (Operand.writable ∘ Destination.accumulator) h))
          (by decide) p ⟨ha, hb⟩
      · exact h.stateWork p ⟨aIn, bIn⟩
      · exact h.stateWork p ⟨bIn, aIn⟩
      · exact local_disjoint h.work _ _ (fun h => different (congrArg (Operand.writable ∘ Destination.scratch) h))
          (by decide) p ⟨ha, hb⟩

theorem Fp6Slot.offset_fits (l : Layout) (s : Fp6Slot) :
    (s.operand 0).offset + 288 ≤ ((s.operand 0).cover l).bytes := by
  cases s with
  | accumulator i => change 96 * (3 * i.val + 0) + 288 ≤ 576; omega
  | scratch i => change 96 * (3 * i.val + 0) + 288 ≤ 1344; omega

theorem Fp6Slot.valid {l : Layout} (fit : l.Valid) (s : Fp6Slot) :
    (fullRegion (s.address l)).Valid := by
  unfold Fp6Slot.address Operand.address
  rw [(s.operand 0).base_cover l]
  exact slice_valid _ _ _ ((s.operand 0).cover_valid fit) (s.offset_fits l) (by decide)

theorem Fp6Slot.inside {l : Layout} (fit : l.Valid) (s : Fp6Slot) (p : Word) :
    (fullRegion (s.address l)).Contains p → ((s.operand 0).cover l).Contains p := by
  unfold Fp6Slot.address Operand.address
  rw [(s.operand 0).base_cover l]
  exact slice_inside _ _ _ ((s.operand 0).cover_valid fit) (s.offset_fits l) (by decide) p

theorem Fp6Slot.coefficient_address (l : Layout) (s : Fp6Slot) (i : Fin 3) :
    (s.operand i).address l = (coefficientRegion (s.address l) i).base := by
  cases s
  · change l.accumulator + BitVec.ofNat 64 (96 * (3 * _ + i.val)) =
      l.accumulator + BitVec.ofNat 64 (96 * (3 * _ + 0)) + BitVec.ofNat 64 (96 * i.val)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    omega
  · change l.scratch + BitVec.ofNat 64 (96 * (3 * _ + i.val)) =
      l.scratch + BitVec.ofNat 64 (96 * (3 * _ + 0)) + BitVec.ofNat 64 (96 * i.val)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    omega

theorem Fp6Slot.coefficient_inside {l : Layout} (fit : l.Valid) (s : Fp6Slot) (i : Fin 3) {p : Word}
    (h : (fp2Region ((s.operand i).address l)).Contains p) : (fullRegion (s.address l)).Contains p := by
  rw [coefficient_address] at h
  exact coefficient_in_full (s.valid fit) i h

theorem Fp6Slot.exhaustive {l : Layout} (fit : l.Valid) (s : Fp6Slot) {p : Word}
    (hit : (fullRegion (s.address l)).Contains p) :
    ∃ i : Fin 3, (fp2Region ((s.operand i).address l)).Contains p := by
  have bounds : (s.address l).toNat ≤ p.toNat ∧ p.toNat < (s.address l).toNat + 288 := hit
  let delta := p.toNat - (s.address l).toNat
  have small : delta < 288 := by omega
  let i : Fin 3 := ⟨delta / 96, by omega⟩
  refine ⟨i, ?_⟩
  rw [coefficient_address]
  have padded : (coefficientRegion (s.address l) i).base.toNat =
      (s.address l).toNat + 96 * i.val := by
    have valid : (s.address l).toNat + 288 ≤ 2 ^ 64 := s.valid fit
    have bounded := i.isLt
    change ((s.address l) + BitVec.ofNat 64 (96 * i.val)).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 96 * i.val < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (s.address l).toNat + 96 * i.val < 2 ^ 64)]
  change (coefficientRegion (s.address l) i).base.toNat ≤ p.toNat ∧
    p.toNat < (coefficientRegion (s.address l) i).base.toNat + 96
  rw [padded]
  change (s.address l).toNat + 96 * (delta / 96) ≤ p.toNat ∧
    p.toNat < (s.address l).toNat + 96 * (delta / 96) + 96
  omega

theorem Fp6Slot.coefficient_injective (s : Fp6Slot) :
    Function.Injective s.coefficient := by
  intro i j same
  cases s <;> simp only [Fp6Slot.coefficient, Destination.accumulator.injEq, Destination.scratch.injEq] at same
  all_goals apply Fin.ext
  all_goals have eq := congrArg Fin.val same
  all_goals simp only at eq
  all_goals omega

theorem Fp6Slot.disjoint {l : Layout} (fit : l.Valid) (a b : Fp6Slot) (different : a ≠ b) :
    (fullRegion (a.address l)).Disjoint (fullRegion (b.address l)) := by
  intro p ⟨left, right⟩
  obtain ⟨i, insideA⟩ := a.exhaustive fit left
  obtain ⟨j, insideB⟩ := b.exhaustive fit right
  refine (a.operand i).disjoint fit (b.operand j) ?_ p ⟨insideA, insideB⟩
  intro same
  have lane := Operand.writable.inj same
  cases a <;> cases b
  · rename_i x y
    simp only [Fp6Slot.coefficient, Destination.accumulator.injEq] at lane
    have eq := congrArg Fin.val lane
    simp only at eq
    exact different (congrArg Fp6Slot.accumulator (Fin.ext (by omega)))
  · contradiction
  · contradiction
  · rename_i x y
    simp only [Fp6Slot.coefficient, Destination.scratch.injEq] at lane
    have eq := congrArg Fin.val lane
    simp only at eq
    exact different (congrArg Fp6Slot.scratch (Fin.ext (by omega)))

theorem Fp6Slot.alias {l : Layout} (fit : l.Valid) (a b : Fp6Slot) :
    a.address l = b.address l ∨ (fullRegion (a.address l)).Disjoint (fullRegion (b.address l)) := by
  by_cases same : a = b
  · exact .inl (congrArg (Fp6Slot.address l) same)
  · exact .inr (a.disjoint fit b same)

theorem Fp6Slot.child_apart {l : Layout} (fit : l.Valid) (s : Fp6Slot) :
    l.child.Disjoint (fullRegion (s.address l)) := by
  intro p ⟨child, inside⟩
  obtain ⟨i, pair⟩ := s.exhaustive fit inside
  exact (s.operand i).child_apart fit p ⟨child, pair⟩

def read2 (l : Layout) (m : Arm64.Memory) (o : Operand) : Fp2 :=
  toFp2 (BlsFp6MulV.representative (readFp2 m (o.address l)).bytes)

def read6 (l : Layout) (m : Arm64.Memory) (s : Fp6Slot) : Fp6 :=
  toFp6 (readFp6 m (s.address l)).bytes

def readLine (l : Layout) (m : Arm64.Memory) : Line :=
  ⟨(readFp2 m l.line).bytes, (readFp2 m (l.line + 96#64)).bytes,
    (readFp2 m (l.line + 192#64)).bytes⟩

def slots (l : Layout) (m : Arm64.Memory) : Values :=
  ⟨fun i => read2 l m (.writable (.accumulator i)),
    fun i => read2 l m (.line i),
    fun i => some (read2 l m (temporary i))⟩

theorem read6_coefficients (l : Layout) (m : Arm64.Memory) (s : Fp6Slot) :
    read6 l m s = ⟨read2 l m (s.operand 0), read2 l m (s.operand 1), read2 l m (s.operand 2)⟩ := by
  simp only [read6, BlsFp6Mul.toFp6, readFp6, BlsFp6Neg.gatherFp6, BlsFp6Neg.Coefficients.bytes,
    read2, Fp6Slot.coefficient_address]

theorem slots_read (l : Layout) (m : Arm64.Memory) (a : Operand) :
    (slots l m).read a = some (read2 l m a) := by
  cases a with
  | line _ => rfl
  | writable d => cases d <;> rfl

theorem slots_read6 (l : Layout) (m : Arm64.Memory) (s : Fp6Slot) :
    (slots l m).read6 s = some (read6 l m s) := by
  simp only [Values.read6, slots_read, read6_coefficients]
  rfl

end Crypto.BlsFp12MulLine
