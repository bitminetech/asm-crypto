import Proofs.BlsG2Uncompress.RISCVFiniteSuccess
import Proofs.BlsG2Uncompress.RISCVFiniteStart
import Proofs.BlsG2Uncompress.RISCVRootReject
import Proofs.BlsG2Uncompress.RISCVInfinityPair

set_option maxRecDepth 24000
set_option maxHeartbeats 540000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp2Add (Element)
open Crypto.BlsG2Uncompress.ARM64 (readMemoryBytes)

variable {base : Addr} {s t a b u v : CPU} {high : Bool} {events : List (List Access)}


structure SerialDone (s t : CPU) : Prop extends SerialResult s t, SerialABI s t where
  fixed : Fixed s t
  rollback : reference (callerBytes s) = none → ∀ p, (callerOutput s).Contains p →
    t.mem.cells p = s.mem.cells p

inductive Entire (base : Addr) (s : CPU) : List (List Access) → CPU → Prop where
  | header {ev t} (run : Replay base s ev t) : Entire base s ev t
  | malformed {front body t} (init : Replay base s front (finiteEntry s))
      (fail : FailedParse base s body t) : Entire base s (front ++ body) t
  | nonsquare {front body t} (init : Replay base s front (finiteEntry s))
      (fail : FailedRoot base s body t) : Entire base s (front ++ body) t
  | success {front body t} (init : Replay base s front (finiteEntry s))
      (ok : Successful base s body t) : Entire base s (front ++ body) t

def instructionBound := 1300 + (400 + (parseLimit + 100)) + (400 + (curveLimit + 100)) +
  (400 + finiteBound)

def PairedRuns (base : Addr) (s t : CPU) : Prop :=
  ∃ ev u v, ev.length ≤ instructionBound ∧ Entire base s ev u ∧ Entire base t ev v ∧
    SerialDone s u ∧ SerialDone t v

theorem ParserRejected.done (h : ParserRejected s t) (start : FiniteStart base s)
    (init : Replay base s events (finiteEntry s)) : SerialDone s t :=
  ⟨h.toSerialResult, h.toSerialABI, Fixed.trans (init.fixed start.ready.image) h.fixed,
    fun _ => h.unchanged start.memory⟩

private theorem impossible_none {α : Type} {v : Option α} (yes : v.isSome = true)
    (no : v = none) : False := by rw [no] at yes; contradiction

theorem FiniteResult.done (h : FiniteResult s t) (start : FiniteStart base s)
    (init : Replay base s events (finiteEntry s)) (ok : (reference (callerBytes s)).isSome = true) :
    SerialDone s t :=
  ⟨h.toSerialResult, h.toSerialABI, Fixed.trans (init.fixed start.ready.image) h.fixed,
    fun bad => False.elim (impossible_none ok bad)⟩

theorem finite_paired (a : FiniteStart base s) (b : FiniteStart base t)
    (la : FiniteLayout base s) (lb : FiniteLayout base t) (same : PairedInput s t)
    (compressed : (callerBytes s)[0] &&& 0x80 ≠ 0)
    (ordinary : (callerBytes s)[0] &&& 0x40 = 0) : PairedRuns base s t := by
  obtain ⟨front, short, p, q, ⟨left⟩, ⟨right⟩, common⟩ := finite_start a b same compressed ordinary
  have malformed (bad : coefficient true (finiteEntry s) = none ∨
      coefficient false (finiteEntry s) = none) : PairedRuns base s t := by
    obtain ⟨body, _, _, len, x, y, hx, hy⟩ := failed_parse_paired left right common bad
    refine ⟨_, _, _, ?_, .malformed p x, .malformed q y, hx.done a p, hy.done b q⟩
    rw [List.length_append]
    exact (Nat.add_le_add short len).trans (by unfold instructionBound; omega)
  cases highOk : coefficient true (finiteEntry s) with
  | none => exact malformed (.inl highOk)
  | some hi =>
    cases lowOk : coefficient false (finiteEntry s) with
    | none => exact malformed (.inr lowOk)
    | some lo =>
      cases root : rootChoice ⟨lo,hi⟩ with
      | none =>
        obtain ⟨_, _, _, len, x, y, hx, hy⟩ :=
          failed_root_paired left right la.curve lb.curve common highOk lowOk root
        refine ⟨_, _, _, ?_, .nonsquare p x, .nonsquare q y, hx.done a p, hy.done b q⟩
        rw [List.length_append]
        exact (Nat.add_le_add short len).trans (by unfold instructionBound; omega)
      | some point =>
        obtain ⟨_, _, _, len, x, y, hx, hy⟩ :=
          success_paired left right la lb common highOk lowOk root
        have ok : (reference (callerBytes s)).isSome = true := by
          rw [left.after_parse highOk lowOk, root]; rfl
        refine ⟨_, _, _, ?_, .success p x, .success q y, hx.done a p ok,
          hy.done b q (by rw [← same.bytes]; exact ok)⟩
        rw [List.length_append]
        exact (Nat.add_le_add short len).trans (Nat.le_add_left _ _)

#print axioms ParserRejected.done
#print axioms FiniteResult.done
#print axioms finite_paired

end Crypto.BlsG2Uncompress.RISCV64
