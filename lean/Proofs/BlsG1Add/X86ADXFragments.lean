import Proofs.BlsG1Add.X86ADXResources
import Proofs.BlsG1Double.X86ADXFragments

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 10000000

namespace Crypto.BlsG1Add.Standard.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.BlsG1Add
open Crypto.BlsG1Add.X86_64
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.P256.ModAdd.X86_64 (LocalForm DataGrants operationChecked operation_checked)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_live_before)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Keccak256 (byteLength)

open Crypto.BlsG1Double.Standard.X86_64.ADX (decodeChunk tape)
open Crypto.BlsG1Double.Standard.X86_64.ADX (wrapper_observes)

def wrapper := code StandardImage.x86ADXCalls delta StandardImage.x86ADXDoubleDelta StandardImage.x86ADXSelectDelta

def decoded := Crypto.Keccak256.decodeSequence decodeChunk Instr.len (byteLength StandardImage.x86ADXInstructions) 0 StandardImage.x86ADXInstructions
def instructionAt := Crypto.Keccak256.instructionAt (some (tape 0 wrapper))
def decodeAt := Crypto.X86_64.FieldReplay.decodeAt decodeChunk StandardImage.x86ADXInstructions

private theorem verified_tape : decoded = some (tape 0 wrapper) := by decide +kernel

theorem decode_at_eq (off : Nat) : decodeAt off = instructionAt off := by
  change Crypto.Keccak256.instructionAt decoded off = _
  rw [verified_tape]
  rfl

def sites : List (Stage × Nat) := List.zip Standard.stages StandardImage.x86ADXCalls

def directCall (i : Instr) : Bool :=
  match i.op with
  | .call (.rel _) => true
  | _ => false

def checkFragment : Nat → List Instr → Bool
  | _, [] => true
  | off, instruction :: tail =>
    decide (instructionAt off = some instruction ∧ off+instruction.len ≤ byteLength StandardImage.x86ADXInstructions ∧ off < 2^64) &&
      operationChecked instruction.op && !directCall instruction &&
      (tail.isEmpty || Crypto.X86_64.linear instruction) && checkFragment (off+instruction.len) tail

def wrapperEvents : List Instr → Cpu → List Event
  | [], _ => []
  | i :: rest, s =>
    (s.rip,i,(Crypto.P256.ModAdd.X86_64.dataAccesses s i).getD []) :: wrapperEvents rest (step i s)

theorem wrapper_events_append (head tail : List Instr) (s : Cpu) :
    wrapperEvents (head ++ tail) s = wrapperEvents head s ++ wrapperEvents tail (execute head s) := by
  induction head generalizing s with
  | nil => rfl
  | cons i rest ih =>
    change _ :: wrapperEvents (rest ++ tail) (step i s) = _ :: (wrapperEvents rest (step i s) ++ wrapperEvents tail (execute rest (step i s)))
    rw [ih]

theorem wrapper_replay {base : Val} {a : Authority} {s : Cpu} {off : Nat} {ops : List Instr}
    (checked : checkFragment off ops = true) (pc : s.rip = base + BitVec.ofNat 64 off)
    (mapped : loaded StandardImage.x86ADXInstructions base s) (code : CodeAuthority StandardImage.x86ADXInstructions base a)
    (data : DataGrants a ops s) (live : (execute ops s).ms = none) :
    ∃ events, LinkedReplay (family base) a s events (execute ops s) ∧
      events.length = ops.length ∧ events = wrapperEvents ops s := by
  induction ops generalizing s off with
  | nil => exact ⟨[], .nil _, rfl, rfl⟩
  | cons i tail ih =>
    simp only [checkFragment, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨⟨⟨parsed, fits, bound⟩, form⟩, ordinary⟩, linear⟩, rest⟩ := checked
    obtain ⟨⟨accesses, observed, grants⟩, later⟩ := data
    have fetchAllowed : ∀ p, DataByte ⟨false, s.rip, i.len⟩ p → canonical p = true ∧ a.executable p := by
      intro p seen
      obtain ⟨j, width, rfl⟩ := seen
      change j < i.len at width
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact code.code _ (by omega)
    have allowed : PermittedAccesses a s i accesses := ⟨fetchAllowed, grants⟩
    have current := execute_live_before (i :: tail) s live
    have localForm : LocalForm i := operation_checked form
    have noCall (displacement : Val) : i.op ≠ .call (.rel displacement) := by
      intro call
      have callForm : directCall i = true := by unfold directCall; rw [call]
      rw [callForm] at ordinary
      cases ordinary
    have exactOp : decodeAt off = some i := (decode_at_eq off).trans parsed
    have fetched := fetch_loaded mapped pc bound exactOp
    have stepped : LinkedReplay (family base) a s [(s.rip, i, accesses)] (step i s) := by
      exact LinkedReplay.step (family := family base) (r := .wrapper) current fetched (.wrapper localForm noCall)
        ((wrapper_observes s i noCall).trans observed) allowed (.nil _)
    cases tail with
    | nil => exact ⟨_, stepped, rfl,by simp [wrapperEvents,observed]⟩
    | cons j js =>
      have nextLive := execute_live_before (j :: js) (step i s) live
      have nextPC := localForm.next_pc current nextLive (by simpa using linear)
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at nextPC
      obtain ⟨after, replay, len, seen⟩ := ih rest nextPC (stepped.keeps_code code mapped) later live
      exact ⟨_, stepped.append replay, by simp [len],by simp [wrapperEvents,observed,seen]⟩

def selDecoded := Crypto.Keccak256.decodeSequence decodeSelectChunk Instr.len
  (byteLength x86SelectInstructions) 0 x86SelectInstructions

def selectAt := Crypto.Keccak256.instructionAt (some (tape 0 selector))
def selectDecodeAt := Crypto.X86_64.FieldReplay.decodeAt decodeSelectChunk x86SelectInstructions

private theorem select_tape : selDecoded = some (tape 0 selector) := by decide +kernel

theorem select_decode_eq (off : Nat) : selectDecodeAt off = selectAt off := by
  change Crypto.Keccak256.instructionAt selDecoded off = _
  rw [select_tape]
  rfl

def checkSelector : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: tail =>
    decide (selectAt off = some i ∧ off+i.len ≤ byteLength x86SelectInstructions ∧ off < 2^64) && selector.any (fun j => decide (i = j)) &&
    (tail.isEmpty || Crypto.X86_64.linear i) && checkSelector (off+i.len) tail

theorem selector_replay {base : Val} {a : Authority} {s : Cpu} {off : Nat} {ops : List Instr}
    (checked : checkSelector off ops = true) (pc : s.rip = Image.selector.address base + BitVec.ofNat 64 off)
    (mapped : loaded x86SelectInstructions (Image.selector.address base) s) (code : CodeAuthority x86SelectInstructions (Image.selector.address base) a)
    (data : DataGrants a ops s) (live : (execute ops s).ms = none) :
    ∃ events, LinkedReplay (family base) a s events (execute ops s) ∧
      events.length = ops.length ∧ events = wrapperEvents ops s := by
  induction ops generalizing s off with
  | nil => exact ⟨[], .nil _, rfl, rfl⟩
  | cons i tail ih =>
    simp only [checkSelector, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨⟨parsed, fits, bound⟩, member⟩, linear⟩, rest⟩ := checked
    obtain ⟨⟨accesses, observed, grants⟩, later⟩ := data
    have fetchAllowed : ∀ p, DataByte ⟨false, s.rip, i.len⟩ p → canonical p = true ∧ a.executable p := by
      intro p seen
      obtain ⟨j, width, rfl⟩ := seen
      change j < i.len at width
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact code.code _ (by omega)
    have allowed : PermittedAccesses a s i accesses := ⟨fetchAllowed, grants⟩
    have current := execute_live_before (i :: tail) s live
    obtain ⟨j, hit, eq⟩ := List.any_eq_true.mp member
    have present : i ∈ selector := (of_decide_eq_true eq).symm ▸ hit
    obtain ⟨localForm, noCall⟩ := selector_local_form present
    have exactOp : selectDecodeAt off = some i := (select_decode_eq off).trans parsed
    have fetched := fetch_loaded mapped pc bound exactOp
    have stepped : LinkedReplay (family base) a s [(s.rip, i, accesses)] (step i s) := by
      exact LinkedReplay.step (family := family base) (r := .selector) current fetched (.wrapper localForm noCall)
        ((wrapper_observes s i noCall).trans observed) allowed (.nil _)
    cases tail with
    | nil => exact ⟨_, stepped, rfl,by simp [wrapperEvents,observed]⟩
    | cons j js =>
      have nextLive := execute_live_before (j :: js) (step i s) live
      have nextPC := localForm.next_pc current nextLive (by simpa using linear)
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at nextPC
      obtain ⟨after, replay, len, seen⟩ := ih rest nextPC (stepped.keeps_code code mapped) later live
      exact ⟨_, stepped.append replay, by simp [len],by simp [wrapperEvents,observed,seen]⟩

set_option maxHeartbeats 20000000 in
theorem scalar_fragments : checkFragment 0 capture = true ∧ checkFragment 781 doubleArgs = true ∧
    checkFragment 797 selectArgs = true ∧ checkFragment 811 resultCopy = true ∧ checkFragment 1075 release = true := by
  decide +kernel

theorem argument_fragments : sites.all (fun (stage,off) =>
    checkFragment (off-argumentBytes stage) (arguments stage)) = true := by
  decide +kernel

end Crypto.BlsG1Add.Standard.X86_64.ADX
