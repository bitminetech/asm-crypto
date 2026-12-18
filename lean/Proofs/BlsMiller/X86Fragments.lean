import Proofs.BlsMiller.X86Child
import Proofs.BlsG2Double.X86Fragments

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 10000000

namespace Crypto.BlsMiller.X86_64

open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX directCall wrapperEvents wrapper_observes)

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.P256.ModAdd.X86_64 (LocalForm DataGrants operationChecked operation_checked)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_live_before)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Keccak256 (byteLength)

def stream (k : Bool) := (wrapper k 0#64).bytes ()
def decoder (k : Bool) := (wrapper k 0#64).decoder ()

/-- The point-copy loops also use a register-only decrement. -/
def checkedOp (i : Instr) : Bool :=
  operationChecked i.op || decide (i = ⟨.un .dec .d (.reg .rcx),2⟩)

omit [FeatureProfile] in
theorem checked_op {i : Instr} (ok : checkedOp i = true) : LocalForm i := by
  simp only [checkedOp,Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with ordinary | rfl
  · exact operation_checked ordinary
  · exact .scalar ⟨.count false .d (.reg .rcx),rfl⟩

def checkFragment (k : Bool) : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: tail =>
    decide (Crypto.X86_64.FieldReplay.decodeAt (decoder k) (stream k) off = some i ∧
      off + i.len ≤ byteLength (stream k) ∧ off < 2^64) &&
    checkedOp i && !directCall i && (tail.isEmpty || Crypto.X86_64.linear i) &&
    checkFragment k (off + i.len) tail

def certified (k : Bool) (sched : Schedule) (args : Stage → List Instr) : Schedule :=
  ⟨fun off s site => sched.checked.grant off s site &&
    checkFragment k off (args s) && decide (site < 2^64 ∧ site + 5 < byteLength (stream k)) &&
    decide ((s.op = .add ∨ s.op = .square) → s.out.bank ≠ .line), sched.next⟩

theorem certified_at {k : Bool} {sched : Schedule} {args : Stage → List Instr}
    {off site : Nat} {s : Stage} (ok : (certified k sched args).grant off s site = true) :
    sched.grant off s site = true ∧ s.left.bank ≠ .line ∧ s.right.bank ≠ .line ∧
    checkFragment k off (args s) = true ∧ site < 2^64 ∧ site + 5 < byteLength (stream k) ∧ reloads s := by
  simp only [certified,Bool.and_eq_true,decide_eq_true_eq] at ok
  have g := Schedule.checked_grant ok.1.1.1
  exact ⟨g.1,g.2.1,g.2.2,ok.1.1.2,ok.1.2.1,ok.1.2.2,ok.2⟩

theorem wrapper_replay {k : Bool} {base : Val} {a : Authority} {s : Cpu} {off : Nat} {ops : List Instr}
    (checked : checkFragment k off ops = true) (pc : s.rip = base + BitVec.ofNat 64 off)
    (mapped : loaded (stream k) base s) (code : CodeAuthority (stream k) base a)
    (data : DataGrants a ops s) (live : (Crypto.ChaCha20.X86_64.execute ops s).ms = none) :
    ∃ events, LinkedReplay (wrapper k base) a s events (Crypto.ChaCha20.X86_64.execute ops s) ∧
      events.length = ops.length ∧ events = wrapperEvents ops s := by
  induction ops generalizing s off with
  | nil => exact ⟨[], .nil _, rfl, rfl⟩
  | cons i tail ih =>
    simp only [checkFragment, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨⟨⟨parsed, fits, bound⟩, form⟩, ordinary⟩, linear⟩, rest⟩ := checked
    obtain ⟨⟨accesses, observed, grants⟩, later⟩ := data
    have fetchAllowed : ∀ p, DataByte ⟨false, s.rip, i.len⟩ p → X86.canonical p = true ∧ a.executable p := by
      intro p seen
      obtain ⟨j, width, rfl⟩ := seen
      change j < i.len at width
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact code.code _ (by omega)
    have allowed : PermittedAccesses a s i accesses := ⟨fetchAllowed, grants⟩
    have current := execute_live_before (i :: tail) s live
    have localForm : LocalForm i := checked_op form
    have noCall (displacement : Val) : i.op ≠ .call (.rel displacement) := by
      intro call
      have callForm : directCall i = true := by unfold directCall; rw [call]
      rw [callForm] at ordinary
      cases ordinary
    have exactOp := parsed
    have fetched := fetch_loaded mapped pc bound exactOp
    have stepped : LinkedReplay (wrapper k base) a s [(s.rip, i, accesses)] (step i s) := by
      exact LinkedReplay.step (family := wrapper k base) (r := ()) current fetched (.wrapper localForm noCall)
        ((wrapper_observes s i noCall).trans observed) allowed (.nil _)
    cases tail with
    | nil => exact ⟨_, stepped, rfl,by simp [wrapperEvents,observed]⟩
    | cons j js =>
      have nextLive := execute_live_before (j :: js) (step i s) live
      have nextPC := localForm.next_pc current nextLive (by simpa using linear)
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at nextPC
      obtain ⟨after, replay, len, seen⟩ := ih rest nextPC (stepped.keeps_code code mapped) later live
      exact ⟨_, stepped.append replay, by simp [len],by simp [wrapperEvents,observed,seen]⟩

#print axioms checked_op
#print axioms certified_at
#print axioms wrapper_replay

end Crypto.BlsMiller.X86_64
