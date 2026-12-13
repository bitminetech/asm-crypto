import Proofs.KzgShiftVals.X86Invocation
import Proofs.BlsFpNeg.X86Path
import Proofs.KzgFrMul.X86Replay
import Proofs.Poly1305.X86Fragments
import Proofs.KzgFrPow.X86Linked

namespace Crypto.Kzg.ShiftVals.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (DataByte Environment Event MemoryEffect ObservedByte ReadsAgree ReportedAccess platformState)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses ScopedAuthority authorized_event)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFpNeg.X86_64 (LocalForm localAccesses localAccesses_overlay local_memory_effect)
open Crypto.X86_64.FieldReplay (loaded fetch fetch_agrees Replay)

inductive Image
  | wrapper | callee

abbrev wrapperDecoder := Crypto.Kzg.ShiftVals.X86_64.decodeChunk

def Image.bytes : Image → List (Array UInt8)
  | .wrapper => x86Instructions
  | .callee => Crypto.Kzg.FrMul.x86Instructions

def Image.address (base : Val) : Image → Val
  | .wrapper => base
  | .callee => multiplyBase base

def Image.decoder : Image → Array UInt8 → Option Instr
  | .wrapper => wrapperDecoder
  | .callee => Crypto.Kzg.FrMul.X86_64.decodeChunk

def wrapper_form {i : Instr} (checked : (Crypto.Poly1305.X86_64.scalarShape i.op).isSome = true) : LocalForm i := by
  obtain ⟨⟨form, eq⟩, _⟩ := Option.isSome_iff_exists.mp checked
  exact .scalar ⟨form, eq⟩

structure CodeAuthority (bytes : List (Array UInt8)) (base : Val) (access : Authority) : Prop where
  code : ∀ j < byteLength bytes,
    canonical (base + BitVec.ofNat 64 j) = true ∧ access.executable (base + BitVec.ofNat 64 j)
  separate : ∀ p, access.executable p → ¬access.writable p

def scaleIndex : Instr := ⟨.shift .shl .q (.reg .rdi) (.imm8 5), 4⟩

private theorem scale_overlay (s : Cpu) (other : Mem) (live : s.ms = none) :
    (step scaleIndex s).mem = s.mem ∧
      step scaleIndex {s with mem := other} = {step scaleIndex s with mem := other} := by
  simp (config := {decide := true}) [scaleIndex, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Value.writeView]

inductive ScalarForm (s : Cpu) : Image → Instr → List DataAccess → Prop where
  | wrapper {i : Instr} {data : List DataAccess} (form : LocalForm i)
      (observed : localAccesses s i = some data) : ScalarForm s .wrapper i data
  | multiply {i : Instr} {data : List DataAccess} (form : Crypto.Kzg.FrMul.X86_64.LocalForm i)
      (observed : Crypto.Kzg.FrMul.X86_64.dataAccesses s i = some data) : ScalarForm s .callee i data
  | directCall (disp : Val) : ScalarForm s .wrapper ⟨.call (.rel disp), 5⟩ [⟨true, s.regs.get .rsp - 8#64, 8⟩]
  | scale : ScalarForm s .wrapper scaleIndex []

private theorem ScalarForm.overlay {r : Image} {i : Instr} {s : Cpu} {data : List DataAccess}
    (form : ScalarForm s r i data) (m : Mem) : ScalarForm {s with mem := m} r i data := by
  cases form with
  | wrapper shape observed => exact .wrapper shape ((localAccesses_overlay _ _ _).trans observed)
  | multiply shape observed => exact .multiply shape ((Crypto.Kzg.FrMul.X86_64.local_accesses_overlay _ _ _).trans observed)
  | directCall d => exact .directCall d
  | scale => exact .scale

private theorem ScalarForm.memory_effect {r : Image} {i : Instr} {s : Cpu} {data : List DataAccess}
    (form : ScalarForm s r i data) (other : Mem) (live : s.ms = none)
    (reads : ReadsAgree data s.mem other) :
    ∃ effect : MemoryEffect, (∀ p, effect.touches p → ObservedByte data true p) ∧
      (step i s).mem = effect.apply s.mem ∧
      step i {s with mem := other} = {step i s with mem := effect.apply other} := by
  cases form with
  | wrapper shape observed => exact local_memory_effect i s other data shape live observed reads
  | multiply shape observed => exact Crypto.Kzg.FrMul.X86_64.memory_effect i s other data shape live observed reads
  | directCall disp =>
    by_cases canonicalTarget : canonical (s.rip + 5#64 + disp) = true
    · rw [step_call_rel (s := s) _ live canonicalTarget,
        step_call_rel (s := {s with mem := other}) _ live canonicalTarget]
      exact ⟨.write .q (s.regs.get .rsp - 8#64) (s.rip + 5#64),
        fun _ hit => ⟨_, List.mem_singleton_self _, rfl, hit⟩, rfl, rfl⟩
    · refine ⟨.none, fun _ h => h.elim, ?_, ?_⟩ <;>
        simp [X86.step, Cpu.stopped, live, Cpu.halt, canonicalTarget, MemoryEffect.apply]
  | scale =>
    have exactStep := scale_overlay s other live
    exact ⟨.none, fun _ h => h.elim, exactStep.1, exactStep.2⟩

inductive LinkedForm (s : Cpu) : Image → Instr → List DataAccess → Prop where
  | scalar {r : Image} {i : Instr} {data : List DataAccess} (form : ScalarForm s r i data) : LinkedForm s r i data
  | load (ea : Ea) (len : Nat) (unlocked : ea.lock = false) :
      LinkedForm s .wrapper ⟨.vload .dqu .x0 ea, len⟩ [⟨false, ea.addr s (s.rip + BitVec.ofNat 64 len), 16⟩]
  | store (ea : Ea) (len : Nat) (unlocked : ea.lock = false) :
      LinkedForm s .wrapper ⟨.vstore .dqu ea .x0, len⟩ [⟨true, ea.addr s (s.rip + BitVec.ofNat 64 len), 16⟩]

theorem LinkedForm.wrapper {s : Cpu} {i : Instr} {data : List DataAccess}
    (form : LocalForm i) (seen : localAccesses s i = some data) : LinkedForm s .wrapper i data :=
  .scalar (.wrapper form seen)

theorem LinkedForm.multiply {s : Cpu} {i : Instr} {data : List DataAccess}
    (form : Crypto.Kzg.FrMul.X86_64.LocalForm i) (seen : Crypto.Kzg.FrMul.X86_64.dataAccesses s i = some data) :
    LinkedForm s .callee i data :=
  .scalar (.multiply form seen)

theorem LinkedForm.directCall {s : Cpu} (d : Val) :
    LinkedForm s .wrapper ⟨.call (.rel d), 5⟩ [⟨true, s.regs.get .rsp - 8#64, 8⟩] :=
  .scalar (.directCall d)

theorem LinkedForm.scale {s : Cpu} : LinkedForm s .wrapper scaleIndex [] := .scalar .scale

private theorem LinkedForm.overlay {r : Image} {i : Instr} {s : Cpu} {data : List DataAccess}
    (form : LinkedForm s r i data) (m : Mem) : LinkedForm {s with mem := m} r i data := by
  cases form with
  | scalar scalar => exact .scalar (scalar.overlay m)
  | load ea len unlocked => exact .load ea len unlocked
  | store ea len unlocked => exact .store ea len unlocked

private theorem vector_load (s : Cpu) (ea : Ea) (len : Nat) (unlocked : ea.lock = false) :
    Crypto.Kzg.FrPow.X86_64.LinkedForm s ⟨.vload .dqu .x0 ea, len⟩
      [⟨false, ea.addr s (s.rip + BitVec.ofNat 64 len), 16⟩] :=
  .load .x0 ea len rfl unlocked rfl

private theorem vector_store (s : Cpu) (ea : Ea) (len : Nat) (unlocked : ea.lock = false) :
    Crypto.Kzg.FrPow.X86_64.LinkedForm s ⟨.vstore .dqu ea .x0, len⟩
      [⟨true, ea.addr s (s.rip + BitVec.ofNat 64 len), 16⟩] :=
  .store .x0 ea len rfl unlocked rfl

theorem LinkedForm.frame {r : Image} {i : Instr} {s : Cpu} {data : List DataAccess}
    (form : LinkedForm s r i data) (live : s.ms = none) (p : Val) (outside : ¬ObservedByte data true p) :
    (step i s).mem.read p = s.mem.read p := by
  cases form with
  | scalar scalar =>
    obtain ⟨effect, touch, memory, _⟩ := scalar.memory_effect s.mem live (fun _ _ => rfl)
    rw [memory]
    exact effect.frame _ _ (fun hit => outside (touch p hit))
  | load ea len unlocked => exact (vector_load s ea len unlocked).frame live p outside
  | store ea len unlocked => exact (vector_store s ea len unlocked).frame live p outside

theorem LinkedForm.locality {r : Image} {i : Instr} {s : Cpu} {data : List DataAccess}
    (form : LinkedForm s r i data) (m : Mem) (live : s.ms = none) (reads : ReadsAgree data s.mem m)
    {scope : BorrowScope} (borrowed : KeepsBorrowed scope s.mem.read m.read) :
    ∃ out, step i {s with mem := m} = {step i s with mem := out} ∧
      KeepsBorrowed scope (step i s).mem.read out.read := by
  cases form with
  | scalar scalar =>
    obtain ⟨effect, _, memory, execution⟩ := scalar.memory_effect m live reads
    exact ⟨effect.apply m, execution, memory ▸ effect.keeps borrowed⟩
  | load ea len unlocked => exact (vector_load s ea len unlocked).locality m live reads borrowed
  | store ea len unlocked => exact (vector_store s ea len unlocked).locality m live reads borrowed

inductive LinkedReplay (base : Val) (authority : Authority) :
    Cpu → List Event → Cpu → Prop where
  | nil (s : Cpu) : LinkedReplay base authority s [] s
  | step {s t : Cpu} {r : Image} {i : Instr} {events : List Event} {data : List DataAccess}
      (live : s.ms = none)
      (fetched : fetch r.decoder r.bytes (Image.address base r) s = some i)
      (form : LinkedForm s r i data) (grants : PermittedAccesses authority s i data)
      (later : LinkedReplay base authority (X86.step i s) events t) :
      LinkedReplay base authority s ((s.rip, i, data) :: events) t

theorem wrapper_linked {base : Val} {authority : Authority} {s t : Cpu} {ops : List Instr}
    {events : List Event} (run : Replay wrapperDecoder x86Instructions base authority s ops events t) :
    LinkedReplay base authority s events t := by
  induction run with
  | nil => exact .nil _
  | step live fetched form observed grants _ ih =>
    exact .step (r := .wrapper) live fetched (.wrapper form observed) grants ih

theorem multiply_linked {base : Val} {authority : Authority} {s t : Cpu} {ops : List Instr}
    {events : List Event} (run : Crypto.Kzg.FrMul.X86_64.Replay (multiplyBase base) authority s ops events t) :
    LinkedReplay base authority s events t := by
  induction run with
  | nil => exact .nil _
  | step live fetched form observed grants _ ih =>
    exact .step (r := .callee) live fetched (.multiply form observed) grants ih

theorem LinkedReplay.append {base : Val} {authority : Authority} {s t u : Cpu}
    {a b : List Event} (one : LinkedReplay base authority s a t)
    (other : LinkedReplay base authority t b u) : LinkedReplay base authority s (a ++ b) u := by
  induction one with
  | nil => exact other
  | step live fetched form grants _ ih => exact .step live fetched form grants (ih other)

private theorem ScalarForm.platform {r : Image} {i : Instr} {s : Cpu} {data : List DataAccess}
    (form : ScalarForm s r i data) (live : s.ms = none) : platformState (step i s) = platformState s := by
  cases form with
  | wrapper shape _ => exact shape.platform s live
  | multiply shape _ => exact shape.platform live
  | directCall disp =>
    by_cases target : canonical (s.rip + 5#64 + disp) = true
    · rw [step_call_rel (s := s) _ live target]
      rfl
    · simp [X86.step, Cpu.stopped, live, Cpu.halt, target, platformState]
  | scale =>
    simp (config := {decide := true}) [scaleIndex, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand,
      Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      Value.writeView, platformState]
    unfold Flags.shiftFlags
    repeat' split <;> rfl

def shiftPlatform (s : Cpu) :=
  (s.fsBase, s.gsBase, s.xmm.set .x0 0#128, s.mxcsr, s.mmx, s.flags.df)

private theorem LinkedForm.platform {r : Image} {i : Instr} {s : Cpu} {data : List DataAccess}
    (form : LinkedForm s r i data) (live : s.ms = none) : shiftPlatform (step i s) = shiftPlatform s := by
  cases form with
  | scalar scalar =>
    exact congrArg (fun p => (p.1, p.2.1, p.2.2.1.set .x0 0#128, p.2.2.2)) (scalar.platform live)
  | load ea len unlocked =>
    simp [shiftPlatform, step, Cpu.stopped, live, Op.lockIllegal, Op.anyLocked, Op.lockable,
      unlocked, VMovKind.aligned, Cpu.setRip, Cpu.setXmm, Xmms.set]
  | store ea len unlocked =>
    simp [shiftPlatform, step, Cpu.stopped, live, Op.lockIllegal, Op.anyLocked, Op.lockable,
      unlocked, VMovKind.aligned, Cpu.setRip, Cpu.writeMem128, Cpu.writeMem]

theorem LinkedReplay.keeps_platform {base : Val} {authority : Authority}
    {s t : Cpu} {events : List Event} (run : LinkedReplay base authority s events t) :
    shiftPlatform t = shiftPlatform s := by
  induction run with
  | nil => rfl
  | step live _ form _ _ ih => exact ih.trans (form.platform live)

theorem LinkedReplay.keeps_code {base : Val} {authority : Authority}
    {s t : Cpu} {events : List Event} (run : LinkedReplay base authority s events t)
    {bytes : List (Array UInt8)} {address : Val} (entry : CodeAuthority bytes address authority)
    (loadedBefore : loaded bytes address s) : loaded bytes address t := by
  induction run with
  | nil => exact loadedBefore
  | @step s t r i events data live _ form grants _ ih =>
    apply ih
    intro j inside
    let p := address + BitVec.ofNat 64 j
    have noStore : ¬ObservedByte data true p := by
      intro hit
      obtain ⟨a, present, writes, witness⟩ := hit
      have allowed := (grants.2 a present p witness).2
      exact entry.separate p (entry.code j inside).2 (by simpa [writes] using allowed)
    change UInt8.ofBitVec ((X86.step i s).mem.read p) = _
    rw [form.frame live p noStore]
    exact loadedBefore j inside

theorem LinkedReplay.keeps_unwritable {base : Val} {authority : Authority}
    {s t : Cpu} {events : List Event} (run : LinkedReplay base authority s events t)
    (p : Val) (readonly : ¬authority.writable p) : t.mem.read p = s.mem.read p := by
  induction run with
  | nil => rfl
  | @step s t r i trace data live _ form grants _ ih =>
    have unstored : ¬ObservedByte data true p := by
      intro hit
      obtain ⟨a, present, writes, witness⟩ := hit
      exact readonly (by simpa [writes] using (grants.2 a present p witness).2)
    exact ih.trans (form.frame live p unstored)

theorem LinkedReplay.borrowed_accesses {base : Val} {authority : Authority}
    {s t : Cpu} {events : List Event} (run : LinkedReplay base authority s events t)
    {scope : BorrowScope} (grant : ScopedAuthority scope authority) :
    ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  induction run with
  | nil => simp
  | step _ _ _ allowed _ ih =>
    intro e present
    rcases List.mem_cons.mp present with rfl | later
    · exact authorized_event grant (fun p hit => (allowed.1 p hit).2)
        (fun a member p hit => (allowed.2 a member p hit).2)
    · exact ih e later

inductive LinkedSchedule (base : Val) (authority : Authority)
    {scope : BorrowScope} (env : Environment scope) : Nat → Cpu → List Event → Cpu → Prop where
  | nil (tick : Nat) (s : Cpu) : LinkedSchedule base authority env tick s [] s
  | step {tick : Nat} {s t : Cpu} {r : Image} {i : Instr} {events : List Event} {data : List DataAccess}
      (live : s.ms = none)
      (fetched : fetch r.decoder r.bytes (Image.address base r) {s with mem := env.memory tick s} = some i)
      (form : LinkedForm s r i data) (grants : PermittedAccesses authority s i data)
      (later : LinkedSchedule base authority env (tick + 1) (X86.step i {s with mem := env.memory tick s}) events t) :
      LinkedSchedule base authority env tick s ((s.rip, i, data) :: events) t

private theorem ambient_grants {authority : Authority} {borrow : BorrowScope} {s : Cpu}
    {i : Instr} {data : List DataAccess} (h : PermittedAccesses (restrict authority borrow) s i data) :
    PermittedAccesses authority s i data := by
  refine ⟨fun p hit => ⟨(h.1 p hit).1, (h.1 p hit).2.1⟩, ?_⟩
  intro access member p hit
  obtain ⟨valid, granted⟩ := h.2 access member p hit
  refine ⟨valid, ?_⟩
  cases w : access.write <;> simp only [w, Bool.false_eq_true, if_false, if_true] at granted ⊢
  · exact granted.1
  · exact granted.1

theorem LinkedSchedule.ambient {base : Val} {authority : Authority} {borrow : BorrowScope}
    {env : Environment borrow} {tick : Nat} {s t : Cpu} {events : List Event}
    (run : LinkedSchedule base (restrict authority borrow) env tick s events t) :
    LinkedSchedule base authority env tick s events t := by
  induction run with
  | nil => exact .nil _ _
  | step live fetched form grants _ rest => exact .step live fetched form (ambient_grants grants) rest

theorem LinkedReplay.scheduled {base : Val} {authority : Authority} {s t : Cpu}
    {events : List Event} (run : LinkedReplay base authority s events t)
    {scope : BorrowScope} (env : Environment scope) (rights : ScopedAuthority scope authority)
    (image : ∀ r : Image, ∀ j < byteLength r.bytes,
      scope.protected (Image.address base r + BitVec.ofNat 64 j))
    (tick : Nat) (m : Mem) (same : KeepsBorrowed scope s.mem.read m.read) :
    ∃ out, LinkedSchedule base authority env tick {s with mem := m} events {t with mem := out} ∧
      KeepsBorrowed scope t.mem.read out.read := by
  induction run generalizing tick m with
  | nil => exact ⟨m, .nil _ _, same⟩
  | @step s t r i events data live fetched form grants _ ih =>
    let current : Cpu := {s with mem := m}
    let incoming := env.memory tick current
    have before : KeepsBorrowed scope s.mem.read incoming.read := same.trans (env.keeps tick current)
    have owned : CallAccess scope (ReportedAccess s.rip i data) :=
      authorized_event (event := (s.rip, i, data)) rights (fun p h => (grants.1 p h).2)
        (fun a location p h => (grants.2 a location p h).2)
    have read : ReadsAgree data s.mem incoming := fun p h => before p (owned.1 p (.inr h))
    obtain ⟨written, stepState, after⟩ := form.locality incoming live read before
    obtain ⟨out, executed, preserved⟩ := ih (tick + 1) written after
    have atSite := (fetch_agrees before (image r)).trans fetched
    refine ⟨out, .step live atSite (form.overlay m) grants ?_, preserved⟩
    change LinkedSchedule base authority env (tick + 1)
      (X86.step i {s with mem := incoming}) events {t with mem := out}
    rw [stepState]
    exact executed

end Crypto.Kzg.ShiftVals.X86_64
