import Proofs.BlsFp12MulStandard.CallSites
import Proofs.BlsFp12Mul.Memory

namespace Crypto.BlsFp12MulStandard

open Crypto.Baseline (Region)
open Crypto.BlsFp12Conjugate (Word slice_valid slice_inside slices_disjoint)
open Crypto.BlsFp12Mul (fp6_bytes_agree)
open Crypto.BlsFp6Neg (fullRegion readFp6)
open Crypto.BlsFp6Mul (toFp6 fromFp6)
open EthLib.Cryptography.Bls (Fp6)

inductive Group where
  | input | other | scratch | sums | result
  deriving DecidableEq

def Group.writable : Group → Bool
  | .input | .other => false
  | _ => true

structure Layout where
  base : Group → Word
  child : Region

def Layout.region (l : Layout) (g : Group) : Region := ⟨l.base g, 576⟩

def Operand.group : Operand → Group
  | .input _ => .input
  | .other _ => .other
  | .scratch _ => .scratch
  | .sums _ => .sums
  | .result _ => .result

def Operand.index : Operand → Fin 2
  | .input i | .other i | .scratch i | .sums i | .result i => i

def Destination.group : Destination → Group
  | .scratch _ => .scratch
  | .sums _ => .sums
  | .result _ => .result

theorem Destination.writable (d : Destination) : d.group.writable = true := by
  cases d <;> rfl

def Destination.index : Destination → Fin 2
  | .scratch i | .sums i | .result i => i

def Pointer.group : Pointer → Group
  | .source x => x.group
  | .target out => out.group

def Pointer.index : Pointer → Fin 2
  | .source x => x.index
  | .target out => out.index

def Layout.address (l : Layout) (g : Group) (i : Fin 2) : Word :=
  l.base g + BitVec.ofNat 64 (288 * i.val)

def Pointer.address (l : Layout) (p : Pointer) : Word := l.address p.group p.index

def Layout.field (l : Layout) (g : Group) (i : Fin 2) : Region := fullRegion (l.address g i)

structure Layout.Valid (l : Layout) : Prop where
  bounds : ∀ g, (l.region g).Valid
  separated : ∀ g h, g ≠ h → (g.writable || h.writable) = true → (l.region g).Disjoint (l.region h)
  childApart : ∀ g, l.child.Disjoint (l.region g)

theorem field_valid {l : Layout} (h : l.Valid) (g : Group) (i : Fin 2) :
    (l.field g i).Valid :=
  slice_valid _ _ _ (h.bounds g) (by change 288 * i.val + 288 ≤ 576; omega) (by decide)

theorem field_inside {l : Layout} (h : l.Valid) (g : Group) (i : Fin 2) (p : Word) :
    (l.field g i).Contains p → (l.region g).Contains p :=
  slice_inside _ _ _ (h.bounds g) (by change 288 * i.val + 288 ≤ 576; omega) (by decide) p

theorem fields_disjoint {l : Layout} (h : l.Valid) {g k : Group} {i j : Fin 2}
    (w : (g.writable || k.writable) = true) (distinct : g ≠ k ∨ i ≠ j) : (l.field g i).Disjoint (l.field k j) := by
  by_cases groups : g = k
  · subst k
    have slots : i.val ≠ j.val := fun eq => distinct.elim (fun bad => bad rfl) (fun bad => bad (Fin.ext eq))
    have iBound : 288 * i.val + 288 ≤ 576 := by omega
    have jBound : 288 * j.val + 288 ≤ 576 := by omega
    rcases lt_or_gt_of_ne slots with before | after
    · exact slices_disjoint _ _ _ _ _ (h.bounds g) (by omega) jBound (by decide) (by decide)
    · intro p both
      exact slices_disjoint _ _ _ _ _ (h.bounds g) (by omega) iBound (by decide) (by decide) p both.symm
  · intro p both
    exact h.separated g k groups w p ⟨field_inside h g i p both.1, field_inside h k j p both.2⟩

def read (l : Layout) (m : Arm64.Memory) (x : Operand) : Fp6 :=
  toFp6 (readFp6 m (l.address x.group x.index)).bytes

structure Step (l : Layout) (site : Site) (before after : Arm64.Memory) : Prop where
  output : (readFp6 after (l.address site.destination.group site.destination.index)).values =
    fromFp6 (site.operation.evaluate (read l before))
  outside : ∀ p, ¬l.child.Contains p → ¬(l.field site.destination.group site.destination.index).Contains p →
    after.cells p = before.cells p

theorem Step.keeps {l : Layout} (valid : l.Valid) {site : Site} {before after : Arm64.Memory}
    (step : Step l site before after) {g : Group} {i : Fin 2}
    (different : site.destination.group ≠ g ∨ site.destination.index ≠ i) :
    readFp6 after (l.address g i) = readFp6 before (l.address g i) := by
  apply fp6_bytes_agree _ _ (field_valid valid g i)
  intro p inside
  exact step.outside p
    (fun child => valid.childApart g p ⟨child, field_inside valid g i p inside⟩)
    (fun output => fields_disjoint valid (by simp [Destination.writable]) different p ⟨output, inside⟩)

inductive Flow (l : Layout) : List Site → Arm64.Memory → Arm64.Memory → Prop where
  | nil (m : Arm64.Memory) : Flow l [] m m
  | step {before middle after : Arm64.Memory} {site : Site} {rest : List Site}
      (head : Step l site before middle) (tail : Flow l rest middle after) :
      Flow l (site :: rest) before after

end Crypto.BlsFp12MulStandard
