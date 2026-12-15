import Proofs.BlsG2Add.X86Entry

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 10000000

namespace Crypto.BlsG2Add.X86_64

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.P256.ModAdd.X86_64 (LocalForm DataGrants operationChecked operation_checked)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_live_before)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Keccak256 (byteLength)

def directCall (i : Instr) : Bool :=
  match i.op with
  | .call (.rel _) => true
  | _ => false

def checkFragment : Nat → List Instr → Bool
  | _, [] => true
  | off, instruction :: tail =>
    decide (decodeAt off = some instruction ∧ off+instruction.len ≤ byteLength selectedInstructions ∧ off < 2^64) &&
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
    (mapped : loaded selectedInstructions base s) (code : CodeAuthority selectedInstructions base a)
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
    have exactOp : decodeAt off = some i := parsed
    have fetched := fetch_loaded mapped pc bound exactOp
    have observedNative : access s i = some accesses := by
      rw [shared_access (.wrapper localForm noCall)]
      exact (BlsG2Double.X86_64.wrapper_observes s i noCall).trans observed
    have stepped : LinkedReplay (family base) a s [(s.rip, i, accesses)] (step i s) := by
      exact LinkedReplay.step (family := family base) (r := ()) current fetched (.shared (.wrapper localForm noCall))
        observedNative allowed (.nil _)
    cases tail with
    | nil => exact ⟨_, stepped, rfl,by simp [wrapperEvents,observed]⟩
    | cons j js =>
      have nextLive := execute_live_before (j :: js) (step i s) live
      have nextPC := localForm.next_pc current nextLive (by simpa using linear)
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at nextPC
      obtain ⟨after, replay, len, seen⟩ := ih rest nextPC (stepped.keeps_code code mapped) later live
      exact ⟨_, stepped.append replay, by simp [len],by simp [wrapperEvents,observed,seen]⟩

theorem capture_fragment : checkFragment 0 capture = true := by
  cases ‹Crypto.BlsG2Double.X86_64.FeatureProfile› with
  | mk fast => cases fast <;> decide +kernel

theorem argument_fragments : sites.all (fun (stage,off) =>
    checkFragment (off-argumentBytes stage) (arguments stage)) = true := by
  cases ‹Crypto.BlsG2Double.X86_64.FeatureProfile› with
  | mk fast => cases fast <;> decide +kernel

end Crypto.BlsG2Add.X86_64
