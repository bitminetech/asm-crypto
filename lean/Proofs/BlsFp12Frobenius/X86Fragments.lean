import Proofs.BlsFp12Frobenius.X86Wrapper
import Proofs.BlsFp12Frobenius.X86WrapperReplay
import Proofs.Poly1305.X86Fragments

namespace Crypto.BlsFp12Frobenius.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (DataByte Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Poly1305.X86_64 (CodeAuthority operationChecked operation_checked execute_live_before)
open Crypto.X86_64.FieldReplay (loaded decodeAt fetch_loaded)
open Crypto.Keccak256 (byteLength)

def wrapperChecked (i : Instr) : Bool :=
  decide (i = positionLoad) || decide (i = degreeLoad) || operationChecked i.op

theorem wrapper_checked {i : Instr} (supported : wrapperChecked i = true) : WrapperForm i := by
  simp only [wrapperChecked, Bool.or_eq_true, decide_eq_true_eq] at supported
  rcases supported with (rfl | rfl) | common
  · exact .position
  · exact .degree
  · exact .common (operation_checked common)

theorem WrapperForm.next_pc {s : Cpu} {i : Instr} (form : WrapperForm i) (live : s.ms = none)
    (after : (step i s).ms = none) (linear : Crypto.X86_64.linear i = true) :
    (step i s).rip = s.rip + BitVec.ofNat 64 i.len := by
  cases form with
  | common f => exact f.next_pc live after linear
  | position => rw [position_load_step s live]; rfl
  | degree => rw [degree_load_step s live]; rfl

def DataGrants (access : Authority) : List Instr → Cpu → Prop
  | [], _ => True
  | i :: tail, s =>
    (∃ events, wrapperAccesses s i = some events ∧
      ∀ a ∈ events, ∀ p, DataByte a p → canonical p = true ∧
        (if a.write then access.writable p else access.readable p)) ∧ DataGrants access tail (step i s)

theorem data_grants_append (access : Authority) (a b : List Instr) (s : Cpu) :
    DataGrants access (a ++ b) s ↔ DataGrants access a s ∧ DataGrants access b (execute a s) := by
  induction a generalizing s with
  | nil => simp [DataGrants, execute]
  | cons i as ih =>
    simp only [List.cons_append, DataGrants, ih, execute, List.foldl_cons, and_assoc]

def checkFragment (bytes : List (Array UInt8)) : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: tail =>
    decide (decodeAt decodeChunk bytes off = some i ∧ off + i.len ≤ byteLength bytes ∧ off < 2 ^ 64) &&
      wrapperChecked i && (tail.isEmpty || Crypto.X86_64.linear i) && checkFragment bytes (off + i.len) tail

theorem preserve_code {bytes : List (Array UInt8)} {base : Val} {access : Authority}
    {i : Instr} {s : Cpu} {seen : List DataAccess} (entry : CodeAuthority bytes base access)
    (code : loaded bytes base s) (form : WrapperForm i) (live : s.ms = none)
    (observed : wrapperAccesses s i = some seen) (permitted : PermittedAccesses access s i seen) :
    loaded bytes base (step i s) := by
  obtain ⟨effect, touch, memory, _⟩ := wrapper_memory_effect i s s.mem seen form live observed (fun _ _ => rfl)
  intro j inside
  let p := base + BitVec.ofNat 64 j
  have noStore : ¬effect.touches p := by
    intro hit
    obtain ⟨a, present, writes, inAccess⟩ := touch p hit
    have allowed := (permitted.2 a present p inAccess).2
    exact entry.separate p (entry.code j inside).2 (by simpa [writes] using allowed)
  change UInt8.ofBitVec ((step i s).mem.read p) = _
  rw [memory, effect.frame _ _ noStore]
  exact code j inside

theorem fragment_replay {bytes : List (Array UInt8)} {base : Val} {access : Authority}
    {s : Cpu} {off : Nat} {ops : List Instr} (check : checkFragment bytes off ops = true)
    (pc : s.rip = base + BitVec.ofNat 64 off) (code : loaded bytes base s)
    (entry : CodeAuthority bytes base access) (data : DataGrants access ops s)
    (live : (execute ops s).ms = none) :
    ∃ events, Replay decodeChunk bytes base access s ops events (execute ops s) := by
  induction ops generalizing s off with
  | nil => exact ⟨[], .nil _⟩
  | cons i tail ih =>
    simp only [checkFragment, Bool.and_eq_true, decide_eq_true_eq] at check
    obtain ⟨⟨⟨⟨decoded, fits, bound⟩, shape⟩, linear⟩, rest⟩ := check
    obtain ⟨⟨events, observed, grants⟩, remaining⟩ := data
    have fetchGranted : ∀ p, DataByte ⟨false, s.rip, i.len⟩ p → canonical p = true ∧ access.executable p := by
      intro p seen
      obtain ⟨j, within, rfl⟩ := seen
      change j < i.len at within
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact entry.code _ (by omega)
    have allowed : PermittedAccesses access s i events := ⟨fetchGranted, grants⟩
    have current := execute_live_before (i :: tail) s live
    have form : WrapperForm i := wrapper_checked shape
    have fetched := fetch_loaded code pc bound decoded
    cases tail with
    | nil => exact ⟨_, .step current fetched form observed allowed (.nil _)⟩
    | cons j js =>
      have nextLive := execute_live_before (j :: js) (step i s) live
      have nextPC := form.next_pc current nextLive (by simpa using linear)
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at nextPC
      obtain ⟨after, replay⟩ := ih rest nextPC (preserve_code entry code form current observed allowed) remaining live
      exact ⟨_, .step current fetched form observed allowed replay⟩

theorem Replay.keeps_code {bytes : List (Array UInt8)} {base : Val} {access : Authority} {s t : Cpu}
    {ops : List Instr} {events : List Event} (replay : Replay decodeChunk bytes base access s ops events t)
    (entry : CodeAuthority bytes base access) (code : loaded bytes base s) : loaded bytes base t := by
  induction replay with
  | nil => exact code
  | step live _ form observed grants _ ih => exact ih (preserve_code entry code form live observed grants)

theorem Replay.append {bytes : List (Array UInt8)} {base : Val} {access : Authority} {s t out : Cpu}
    {a b : List Instr} {x y : List Event} (front : Replay decodeChunk bytes base access s a x t)
    (back : Replay decodeChunk bytes base access t b y out) : Replay decodeChunk bytes base access s (a ++ b) (x ++ y) out := by
  induction front with
  | nil => exact back
  | step live fetched form observed grants _ ih => exact .step live fetched form observed grants (ih back)

inductive Fragment where
  | capture | addresses | copy | prepareNegate | prepareMultiply | count | leave

def Fragment.ops : Fragment → List Instr
  | .capture => X86_64.capture
  | .addresses => X86_64.addresses
  | .copy => X86_64.copy
  | .prepareNegate => readyNegate
  | .prepareMultiply => readyMultiply
  | .count => X86_64.count
  | .leave => Crypto.HMACSHA256.X86_64.returnCode 104#64 4

def Fragment.offset : Fragment → Nat
  | .capture => 0
  | .addresses => 30
  | .copy => 60
  | .prepareNegate => 144
  | .prepareMultiply => 159
  | .count => 179
  | .leave => 193

set_option maxRecDepth 18000 in
theorem fragment_image (f : Fragment) : checkFragment selectedInstructions f.offset f.ops = true := by
  cases ‹FeatureProfile› with | mk fast => cases fast <;> cases f <;> decide +kernel

end Crypto.BlsFp12Frobenius.X86_64
