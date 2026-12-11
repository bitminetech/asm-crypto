import Proofs.BlsG1InSubgroup.X86FieldArguments
import Proofs.BlsG1InSubgroup.X86ScalarEntry
import Proofs.BlsG1InSubgroup.X86WrapperMarkers
import Proofs.BlsG1Compress.X86Fragments

namespace Crypto.BlsG1InSubgroup.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG1InSubgroup.Image
open Crypto.BlsG1Compress.X86_64 (directCall wrapper_observes)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.X86_64.Linked (Family LinkedReplay CodeAuthority)
open Crypto.P256.ModAdd.X86_64 (LocalForm DataGrants operationChecked operation_checked)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_live_before)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Keccak256 (byteLength)

set_option maxRecDepth 20000
set_option maxHeartbeats 9500000

def wrapperBytes (adx : Bool) : List (Array UInt8) :=
  if adx then x86ADXInstructions else x86Instructions

def setRegister (op : Op) : Bool :=
  match op with
  | .setcc _ (.reg _ false) => true
  | _ => false

open Crypto.ARM64.Imported (DataAccess)

def localAccesses (s : Cpu) (i : Instr) : Option (List DataAccess) :=
  if setRegister i.op then some [] else Crypto.P256.ModAdd.X86_64.dataAccesses s i

def WrapperData (a : Authority) : List Instr → Cpu → Prop
  | [], _ => True
  | i :: rest, s =>
    (∃ data, localAccesses s i = some data ∧
      ∀ d ∈ data, ∀ p, DataByte d p →
        canonical p = true ∧ (if d.write then a.writable p else a.readable p)) ∧
      WrapperData a rest (step i s)

theorem wrapper_data_of_grants {a : Authority} {ops : List Instr} {s : Cpu}
    (grants : DataGrants a ops s) : WrapperData a ops s := by
  induction ops generalizing s with
  | nil => trivial
  | cons i rest ih =>
    refine ⟨?_, ih grants.2⟩
    by_cases flag : setRegister i.op = true
    · exact ⟨[], by simp [localAccesses,flag], by simp⟩
    · obtain ⟨data,seen,read⟩ := grants.1
      exact ⟨data, by simpa [localAccesses,flag] using seen, read⟩

private theorem local_getD (s : Cpu) (i : Instr) :
    (localAccesses s i).getD [] = (Crypto.P256.ModAdd.X86_64.dataAccesses s i).getD [] := by
  obtain ⟨op,length⟩ := i
  unfold localAccesses
  simp only
  split
  · rename_i flag
    unfold setRegister at flag
    split at flag
    · rfl
    · cases flag
  · rfl

abbrev sharedFamily := Crypto.BlsG1Compress.X86_64.family 0

inductive WrapperForm : Unit → Instr → Prop where
  | shared {i : Instr} (form : Crypto.BlsG1Compress.X86_64.Form () i)
      (ordinary : setRegister i.op = false) : WrapperForm () i
  | setReg (cc : Cc) (r : GPR) (length : Nat) : WrapperForm () ⟨.setcc cc (.reg r), length⟩

def wrapperFamily (adx : Bool) (base : Val) : Family Unit where
  bytes := fun _ => wrapperBytes adx
  address := fun _ => base
  decoder := fun _ => decodeChunk
  form := WrapperForm
  observes := fun _ s i => if setRegister i.op then some [] else sharedFamily.observes () s i
  observes_overlay := by
    intro _ s m i
    split
    · rfl
    · exact sharedFamily.observes_overlay () s m i
  memory_effect := by
    intro region i form s m data live observed reads
    cases form with
    | shared shape ordinary =>
      simp only [ordinary, Bool.false_eq_true, if_false] at observed
      exact sharedFamily.memory_effect shape s m data live observed reads
    | setReg cc r length =>
      have overlay : ({s with mem := m} : Cpu).ms = none := live
      rw [step_setcc_reg cc r live, step_setcc_reg cc r overlay]
      exact ⟨.none, fun _ impossible => impossible.elim, rfl, rfl⟩
  platform := by
    intro region i form s live
    cases form with
    | shared shape _ => exact sharedFamily.platform shape s live
    | setReg cc r length => rw [step_setcc_reg cc r live]; rfl


def wrapperOperation (op : Op) : Bool := operationChecked op || setRegister op

private theorem wrapper_form {i : Instr} (check : wrapperOperation i.op = true)
    (noCall : ∀ displacement, i.op ≠ .call (.rel displacement)) : WrapperForm () i := by
  have alternatives : operationChecked i.op = true ∨ setRegister i.op = true := by
    simpa [wrapperOperation, Bool.or_eq_true] using check
  by_cases flag : setRegister i.op = true
  ·
    obtain ⟨op, length⟩ := i
    change setRegister op = true at flag
    unfold setRegister at flag
    split at flag
    · exact .setReg _ _ _
    · cases flag
  · exact .shared (.wrapper (operation_checked (alternatives.resolve_right flag)) noCall)
      (Bool.eq_false_iff.mpr flag)

private theorem WrapperForm.next_pc {s : Cpu} {i : Instr} (form : WrapperForm () i)
    (noCall : ∀ displacement, i.op ≠ .call (.rel displacement)) (live : s.ms = none)
    (after : (step i s).ms = none) (linear : Crypto.X86_64.linear i = true) :
    (step i s).rip = s.rip + BitVec.ofNat 64 i.len := by
  cases form with
  | shared shape _ =>
    cases shape with
    | wrapper f _ => exact f.next_pc live after linear
    | call displacement => exact (noCall displacement rfl).elim
  | setReg cc r length => rw [step_setcc_reg cc r live]

def checkWrapper : Bool → Nat → List Instr → Bool
  | _, _, [] => true
  | adx, off, i :: rest =>
    decide (wrapperAt adx off = some i ∧ off + i.len ≤ byteLength (wrapperBytes adx) ∧ off < 2^64) &&
      wrapperOperation i.op && !directCall i &&
      (rest.isEmpty || Crypto.X86_64.linear i) && checkWrapper adx (off + i.len) rest

theorem wrapper_replay {adx : Bool} {base : Val} {a : Authority} {s : Cpu} {off : Nat} {ops : List Instr}
    (checked : checkWrapper adx off ops = true) (pc : s.rip = base + BitVec.ofNat 64 off)
    (mapped : loaded (wrapperBytes adx) base s) (code : CodeAuthority (wrapperBytes adx) base a)
    (data : WrapperData a ops s) (live : (execute ops s).ms = none) :
    ∃ events, LinkedReplay (wrapperFamily adx base) a s events (execute ops s) ∧
      events.length = ops.length ∧ events = Crypto.BlsG1Compress.X86_64.wrapperEvents ops s := by
  induction ops generalizing s off with
  | nil => exact ⟨[], .nil _, rfl, rfl⟩
  | cons i tail ih =>
    simp only [checkWrapper, Bool.and_eq_true, decide_eq_true_eq] at checked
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
    have noCall (displacement : Val) : i.op ≠ .call (.rel displacement) := by
      intro call
      have callForm : directCall i = true := by unfold directCall; rw [call]
      rw [callForm] at ordinary
      cases ordinary
    have localForm : WrapperForm () i := wrapper_form form noCall
    have fetched := fetch_loaded (decoder := decodeChunk) mapped pc bound parsed
    have seen : (wrapperFamily adx base).observes () s i = some accesses := by
      change (if setRegister i.op then some [] else sharedFamily.observes () s i) = _
      rw [show sharedFamily.observes () s i = _ from wrapper_observes s i noCall]
      exact observed
    have accessesExact : (Crypto.P256.ModAdd.X86_64.dataAccesses s i).getD [] = accesses := by
      rw [← local_getD s i, observed]
      rfl
    have stepped : LinkedReplay (wrapperFamily adx base) a s [(s.rip, i, accesses)] (step i s) := by
      exact LinkedReplay.step (family := wrapperFamily adx base) (r := ()) current fetched localForm
        seen allowed (.nil _)
    cases tail with
    | nil => exact ⟨_, stepped, rfl,by simp [Crypto.BlsG1Compress.X86_64.wrapperEvents,accessesExact]⟩
    | cons j js =>
      have nextLive := execute_live_before (j :: js) (step i s) live
      have nextPC := localForm.next_pc noCall current nextLive (by simpa using linear)
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at nextPC
      obtain ⟨after, replay, len, seen⟩ := ih rest nextPC (stepped.keeps_code code mapped) later live
      exact ⟨_, stepped.append replay, by simp [len],by simp [Crypto.BlsG1Compress.X86_64.wrapperEvents,accessesExact,seen]⟩

theorem checked_scalar_arguments (adx again : Bool) :
    checkWrapper adx (scalarSetupOffset again) (scalarArgs again) = true := by
  cases adx <;> cases again <;> decide +kernel

theorem checked_capture (adx : Bool) : checkWrapper adx 0 captureCode = true := by cases adx <;> decide +kernel

theorem checked_release (adx : Bool) : checkWrapper adx 634 releaseCode = true := by cases adx <;> decide +kernel

theorem checked_result (adx : Bool) : checkWrapper adx 613 resultCode = true := by cases adx <;> decide +kernel

theorem checked_probe (adx : Bool) (probe : Probe) :
    checkWrapper adx probe.start probe.code = true := by
  cases adx <;> cases probe <;> decide +kernel

theorem checked_markers (adx : Bool) :
    checkWrapper adx 71 inputMarkers = true ∧
    checkWrapper adx 173 productMarkers = true ∧
    checkWrapper adx 421 compareMarkers = true := by
  cases adx <;> decide +kernel

theorem checked_compare (adx : Bool) : checkWrapper adx 301 compareCode = true := by
  cases adx <;> decide +kernel

theorem checked_field_arguments (adx : Bool) (site : Fin 10) :
    checkWrapper adx (fieldSetupOffset site) (fieldSetup site) = true := by
  cases adx <;> fin_cases site <;> decide +kernel

def wrapperCallEvent (adx : Bool) (site : Fin 12) (s : Cpu) : Event :=
  (s.rip, callInstruction adx site, [⟨true, s.regs.get .rsp - 8#64, 8⟩])

theorem wrapper_call_replay (adx : Bool) (site : Fin 12) {base : Val} {a : Authority} {s : Cpu}
    (pc : s.rip = base + BitVec.ofNat 64 (callOffset adx site))
    (live : s.ms = none) (mapped : loaded (wrapperBytes adx) base s)
    (code : CodeAuthority (wrapperBytes adx) base a)
    (stack : ∀ j < 8, let p := s.regs.get .rsp - 8#64 + BitVec.ofNat 64 j
        canonical p = true ∧ a.writable p) :
    LinkedReplay (wrapperFamily adx base) a s [wrapperCallEvent adx site s]
      (step (callInstruction adx site) s) := by
  have fit : ∀ adx : Bool, ∀ site : Fin 12,
      callOffset adx site + 5 ≤ byteLength (wrapperBytes adx) ∧ callOffset adx site < 2^64 := by
    decide +kernel
  have fetched := fetch_loaded (decoder := decodeChunk) mapped pc (fit adx site).2 (calls_decoded adx site)
  have allowed : PermittedAccesses a s (callInstruction adx site) (wrapperCallEvent adx site s).2.2 := by
    constructor
    · rintro _ ⟨j, inside, rfl⟩
      change j < 5 at inside
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact code.code _ (by have := (fit adx site).1; omega)
    · rintro access seen p ⟨j, inside, rfl⟩
      obtain rfl := List.mem_singleton.mp seen
      exact stack j inside
  exact LinkedReplay.step (family := wrapperFamily adx base) (r := ()) live fetched
    (.shared (.call _) rfl) rfl allowed (.nil _)

#print axioms wrapper_replay
#print axioms checked_scalar_arguments
#print axioms checked_capture
#print axioms checked_release
#print axioms checked_result
#print axioms wrapper_call_replay


end Crypto.BlsG1InSubgroup.X86_64
