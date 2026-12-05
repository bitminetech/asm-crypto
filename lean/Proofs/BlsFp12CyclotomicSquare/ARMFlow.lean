import Proofs.BlsFp12CyclotomicSquare.Memory
import Proofs.BlsFp12MulLine.Values

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000

namespace Crypto.BlsFp12CyclotomicSquare.ARM64

open Crypto.Baseline (Region)
open Crypto.BlsFp6Neg (readFp2 fp2_bytes_agree)
open Crypto.BlsFp6Mul (fromFp2 toFp2)
open Crypto.BlsFp6MulV (representative)
open Crypto.BlsFp12MulLine (validated_fp2 decoded_fp2 recovered_fp2)
open Crypto.X25519.Add (Word)
open EthLib.Cryptography.Bls (Fp2 Fp12)

def decode2 (c : BlsFp2Add.Coefficients) : Fp2 := toFp2 (representative c.bytes)

def memoryValues (l : Layout) (m : Arm64.Memory) : Values where
  inPlace := l.inPlace
  input i := decode2 (readFp2 m ((Operand.input i).address l))
  output i := some (decode2 (readFp2 m ((Destination.output i).address l)))
  scratch i := some (decode2 (readFp2 m ((Operand.scratch i).address l)))

structure Realizes (l : Layout) (m : Arm64.Memory) (v : Values) : Prop where
  mode : v.inPlace = l.inPlace
  input : ∀ i, (readFp2 m ((Operand.input i).address l)).values = fromFp2 (v.input i)
  output : ∀ i a, v.output i = some a →
    (readFp2 m ((Destination.output i).address l)).values = fromFp2 a
  scratch : ∀ i a, v.scratch i = some a →
    (readFp2 m ((Operand.scratch i).address l)).values = fromFp2 a

structure Step (l : Layout) (site : Site) (m n : Arm64.Memory) : Prop where
  sound : ∃ value, site.operation.evaluate (memoryValues l m) = some value ∧
    (readFp2 n (site.destination.address l)).values = fromFp2 value
  frame : ∀ p, ¬l.child.Contains p → ¬(site.destination.region l).Contains p → n.cells p = m.cells p

theorem Realizes.read {l : Layout} {m : Arm64.Memory} {v : Values}
    (h : Realizes l m v) {a : Operand} {value : Fp2} (found : v.read a = some value) :
    (readFp2 m (a.address l)).values = fromFp2 value := by
  cases a with
  | input i =>
    have same : v.input i = value := Option.some.inj found
    exact (h.input i).trans (congrArg fromFp2 same)
  | scratch i =>
    exact h.scratch i value found

theorem Realizes.readable {l : Layout} {m : Arm64.Memory} {v : Values}
    (h : Realizes l m v) {a : Operand} {value : Fp2} (found : v.read a = some value) :
    (readFp2 m (a.address l)).canonical := validated_fp2 _ _ (h.read found)

theorem Realizes.decode_read {l : Layout} {m : Arm64.Memory} {v : Values}
    (h : Realizes l m v) {a : Operand} {value : Fp2} (found : v.read a = some value) :
    (memoryValues l m).read a = some value := by
  have eq := recovered_fp2 _ _ (h.read found)
  cases a <;> exact congrArg some eq

def entryValue (l : Layout) (m : Arm64.Memory) : Fp12 :=
  let a := (memoryValues l m).input
  ⟨⟨a 0, a 1, a 2⟩, ⟨a 3, a 4, a 5⟩⟩

theorem entry_realizes (l : Layout) (m : Arm64.Memory)
    (canonical : ∀ i : Fin 6, (readFp2 m ((Operand.input i).address l)).canonical) :
    Realizes l m (initialValues l.inPlace (entryValue l m)) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> exact (decoded_fp2 _ (canonical _)).symm
  · intro i a impossible
    cases impossible
  · intro i a impossible
    cases impossible

theorem kept_operand {l : Layout} (fit : l.Valid) {site : Site} {m n : Arm64.Memory}
    (step : Step l site m n) (a : Operand) (apart : (site.destination.region l).Disjoint (a.region l)) :
    readFp2 n (a.address l) = readFp2 m (a.address l) := by
  apply fp2_bytes_agree _ _
  · rw [a.fp2Region_address]
    exact a.valid fit
  · intro p hp
    rw [a.fp2Region_address] at hp
    exact step.frame p (fun hc => a.apart_child fit p ⟨hc, hp⟩) (fun hd => apart p ⟨hd, hp⟩)

theorem kept_output {l : Layout} (fit : l.Valid) {site : Site} {m n : Arm64.Memory}
    (step : Step l site m n) (i : Fin 6) (different : site.destination ≠ .output i) :
    readFp2 n ((Destination.output i).address l) = readFp2 m ((Destination.output i).address l) := by
  apply fp2_bytes_agree _ _
  · rw [Destination.fp2Region_address]
    exact (Destination.output i).valid fit
  · intro p hp
    rw [Destination.fp2Region_address] at hp
    exact step.frame p (fun hc => (Destination.output i).apart_child fit p ⟨hc, hp⟩)
      (fun hd => site.destination.output_apart fit i different p ⟨hd, hp⟩)

theorem Realizes.store {l : Layout} (fit : l.Valid) {site : Site} {m n : Arm64.Memory}
    (step : Step l site m n) {v : Values} (h : Realizes l m v) (value : Fp2)
    (written : (readFp2 n (site.destination.address l)).values = fromFp2 value) :
    Realizes l n (v.store value site.destination) := by
  constructor
  · cases site.destination <;> exact h.mode
  · intro i
    cases d : site.destination with
    | scratch j =>
      have apart := Destination.input_apart fit (.scratch j) i (.inr (fun eq => Destination.noConfusion eq))
      have keep := kept_operand fit step (.input i) (by rw [d]; exact apart)
      simp only [Values.store]
      rw [keep]
      exact h.input i
    | output j =>
      by_cases copy : l.inPlace = true ∧ i = j
      · rcases copy with ⟨same, rfl⟩
        have address := same_output_input same i
        have pub : v.inPlace = true := h.mode.trans same
        rw [← address]
        simpa only [Values.store, pub, Bool.true_and, beq_self_eq_true, if_true, d] using written
      · have apart : l.inPlace = false ∨ site.destination ≠ .output i := by
          cases same : l.inPlace
          · exact .inl rfl
          · right
            intro eq
            apply copy
            exact ⟨same, (Destination.output.inj (d.symm.trans eq)).symm⟩
        have keep := kept_operand fit step (.input i) (site.destination.input_apart fit i apart)
        rw [keep]
        have test : (v.inPlace && (i == j)) = false := by
          cases a : v.inPlace <;> simp only [Bool.false_and, Bool.true_and]
          cases e : i == j
          · rfl
          · exact (copy ⟨h.mode.symm.trans a, beq_iff_eq.mp e⟩).elim
        simpa only [Values.store, test, Bool.false_eq_true, if_false] using h.input i
  · intro i a got
    by_cases here : site.destination = .output i
    · rw [here] at got written
      change (if i = i then some value else v.output i) = some a at got
      rw [if_pos rfl] at got
      have equal : value = a := Option.some.inj got
      rw [equal] at written
      exact written
    · have keep := kept_output fit step i here
      rw [keep]
      apply h.output i a
      cases d : site.destination with
      | scratch => rw [d] at got; exact got
      | output j =>
        have diff : i ≠ j := fun eq => here (d.trans (congrArg Destination.output eq.symm))
        simpa only [d, Values.store, if_neg diff] using got
  · intro i a got
    by_cases here : site.destination = .scratch i
    · rw [here] at got written
      change (if i = i then some value else v.scratch i) = some a at got
      rw [if_pos rfl] at got
      have equal : value = a := Option.some.inj got
      rw [equal] at written
      exact written
    · have keep := kept_operand fit step (.scratch i) (site.destination.scratch_apart fit i here)
      rw [keep]
      apply h.scratch i a
      cases d : site.destination with
      | output => rw [d] at got; exact got
      | scratch j =>
        have diff : i ≠ j := fun eq => here (d.trans (congrArg Destination.scratch eq.symm))
        simpa only [d, Values.store, if_neg diff] using got

end Crypto.BlsFp12CyclotomicSquare.ARM64
