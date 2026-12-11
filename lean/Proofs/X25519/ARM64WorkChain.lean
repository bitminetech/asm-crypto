import Proofs.X25519.ARM64WorkCall
import Proofs.X25519.LadderFunctional

namespace Crypto.X25519.Ladder.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (Replay localInstruction local_permissions local_codeLoaded
  checkStraightLine_permitted)
open Crypto.X25519.Mul.Standard.ARM64 (scratch StackRead StackWrite)

theorem replay_keeps_other_image {source image : Arm64.Program} {s out : Arm64.State}
    {code : List Arm64.Instr} {events : List InstructionObservation}
    (replay : Replay source s code events out) (forms : code.all localInstruction = true)
    (loaded : image.CodeLoaded s.mem) : image.CodeLoaded out.mem := by
  induction replay with
  | nil => exact loaded
  | @step s _ op _ _ _ _ _ _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at forms
    exact ih forms.2 (local_codeLoaded op forms.1 s loaded)

theorem replay_mem_permissions {image : Arm64.Program} {s out : Arm64.State}
    {code : List Arm64.Instr} {events : List InstructionObservation}
    (replay : Replay image s code events out) (forms : code.all localInstruction = true) :
    ∀ p, out.mem.perm p = s.mem.perm p := by
  induction replay with
  | nil => intro p; rfl
  | @step s _ op _ _ _ _ _ _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at forms
    intro p
    exact (ih forms.2 p).trans (local_permissions op forms.1 s p)

theorem replay_state {image : Arm64.Program} {s out : Arm64.State}
    {code : List Arm64.Instr} {events : List InstructionObservation}
    (replay : Replay image s code events out) : out = runDecoded code s := by
  induction replay with
  | nil => rfl
  | step _ _ _ _ ih => exact ih

structure WorkReady (base : BitVec 64) (s : Arm64.State) : Prop where
  top : (image base).CodeLoaded s.mem
  bodies : ∀ job : Work, (WorkImage job (base +
    BitVec.ofNat 64 (routineOffset (CallPlan.work job).routine))).CodeLoaded s.mem
  slots : StackSlots s
  aligned : s.spAligned = true
  stack : StackRead s.mem (scratch s) ∧ StackWrite s.mem (scratch s)
  running : s.status = .Running

theorem InvokedWork.ready {base : BitVec 64} {i : Fin 24} {job : Work} {s out : Arm64.State}
    (run : InvokedWork base i job s out) (ready : WorkReady base s) : WorkReady base out := by
  obtain ⟨prepared, _, entry, _, ⟨_, body⟩, effect, _⟩ := run.lowered
  have bodyForms := allWorkLocal job
  have h := replay_state entry
  subst prepared
  obtain ⟨_, _, prepMem, _, _⟩ := (planAt i).prepare_effect s
  have enteredMem := (callee_registers i (runDecoded (planAt i).prepare s)).2.2.2.2.2.1.trans prepMem
  have kept p := (replay_mem_permissions body bodyForms p).trans (congrArg (fun m : Arm64.Memory => m.perm p) enteredMem)
  have keeps_image {other : Arm64.Program} (loaded : other.CodeLoaded s.mem) :
      other.CodeLoaded out.mem :=
    replay_keeps_other_image body bodyForms (enteredMem.symm ▸ loaded)
  have canWrite (p : BitVec 64) (n : Nat) : out.mem.canWrite p n = s.mem.canWrite p n := by
    apply Bool.eq_iff_iff.mpr
    simp only [Arm64.Memory.canWrite, allPerm_true_iff, kept]
  refine ⟨keeps_image ready.top, fun job => keeps_image (ready.bodies job), ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩,
    run.running⟩
  · intro slot index
    rw [effect.sp]
    exact effect.readable _ _ (ready.slots.reads slot index)
  · intro slot index
    rw [effect.sp, canWrite]
    exact ready.slots.writes slot index
  · unfold Arm64.State.spAligned
    rw [effect.sp]
    exact ready.aligned
  · intro index
    rw [scratch, effect.sp]
    exact effect.readable _ _ (ready.stack.1 index)
  · intro index
    rw [scratch, effect.sp, canWrite]
    exact ready.stack.2 index

private theorem work_count : workSchedule.length = 18 := by decide +kernel

def workAt (i : Fin 18) : Work := workSchedule[i.val]'(by simpa only [work_count] using i.isLt)

def workSite (i : Fin 18) : Fin 24 := ⟨i.val + 2, by have := i.isLt; omega⟩

set_option maxRecDepth 8192 in
private theorem work_at_site (i : Fin 18) : planAt (workSite i) = .work (workAt i) := by
  have n : i.val < workSchedule.length := by simpa only [work_count] using i.isLt
  have mapped : i.val < (workSchedule.map CallPlan.work).length := by simpa only [List.length_map] using n
  have front :
      planAt (workSite i) = (workSchedule.map CallPlan.work)[i.val]'mapped := by
    simp only [planAt, plans, workSite, List.append_assoc]
    have after : swapPlans.length ≤ i.val + 2 := by change 2 ≤ i.val + 2; omega
    rw [List.getElem_append_right after]
    let last := swapPlans ++ [.inverse .temp .z2, .work (.mul .d .x2 .temp)]
    have inside : i.val + 2 - 2 < ((workSchedule.map CallPlan.work) ++ last).length := by
      rw [Nat.add_sub_cancel, List.length_append]
      omega
    change ((workSchedule.map CallPlan.work) ++ last)[i.val + 2 - 2]'inside = _
    simp only [Nat.add_sub_cancel]
    rw [List.getElem_append_left mapped]
  rw [front, List.getElem_map]
  rfl

def fieldPC (index : Nat) : Nat :=
  if inside : index < 18 then prepareOffset (workSite ⟨index, inside⟩) else 476

private theorem work_next_site (i : Fin 18) :
    BitVec.ofNat 64 (siteAt (workSite i)) + 4#64 = BitVec.ofNat 64 (fieldPC (i.val + 1)) := by
  have h : ∀ (i : Fin 18),
      BitVec.ofNat 64 (siteAt (workSite i)) + 4#64 = BitVec.ofNat 64 (fieldPC (i.val + 1)) := by
    decide +kernel
  exact h i

inductive WorkCalls (base : BitVec 64) : Nat → Nat → Arm64.State → Arm64.State → Prop where
  | nil (index : Nat) (s : Arm64.State) : WorkCalls base index 0 s s
  | cons {index count : Nat} {s middle out : Arm64.State} (inside : index < 18)
      (head : InvokedWork base (workSite ⟨index, inside⟩) (workAt ⟨index, inside⟩) s middle)
      (tail : WorkCalls base (index + 1) count middle out) : WorkCalls base index (count + 1) s out

theorem invoke_work_chain (base : BitVec 64) (count index : Nat) (within : index + count ≤ 18)
    (s : Arm64.State) (pc : s.pc = base + BitVec.ofNat 64 (fieldPC index))
    (ready : WorkReady base s) :
    ∃ out, WorkCalls base index count s out ∧ WorkReady base out ∧
      out.pc = base + BitVec.ofNat 64 (fieldPC (index + count)) := by
  induction count generalizing index s with
  | zero => exact ⟨s, .nil index s, ready, by simpa only [Nat.add_zero] using pc⟩
  | succ count tail =>
    have inside : index < 18 := by omega
    let item : Fin 18 := ⟨index, inside⟩
    let site := workSite item
    let job := workAt item
    have start : s.pc = base + BitVec.ofNat 64 (prepareOffset site) := by
      rw [fieldPC, dif_pos inside] at pc
      exact pc
    obtain ⟨middle, invoked⟩ := invoke_work site job (work_at_site item) start ready.running
      ready.top (ready.bodies job) ready.slots ready.aligned ready.stack
    have middlePC : middle.pc = base + BitVec.ofNat 64 (fieldPC (index + 1)) := by
      rw [invoked.returned, BitVec.add_assoc]
      exact congrArg (base + ·) (work_next_site item)
    obtain ⟨out, rest, resources, next⟩ := tail (index + 1) (by omega) middle middlePC (invoked.ready ready)
    refine ⟨out, .cons inside invoked rest, resources, ?_⟩
    have same : index + (count + 1) = index + 1 + count := by omega
    rw [same]
    exact next

theorem WorkCalls.transcript {base : BitVec 64} {index count : Nat} {s out : Arm64.State}
    (calls : WorkCalls base index count s out) :
    WorkTranscript ((workSchedule.drop index).take count) (fieldImage s.mem s.sp)
      (fieldImage out.mem out.sp) := by
  induction calls with
  | nil => simp only [List.take_zero]; exact .nil _
  | @cons index count s middle out inside head _ ih =>
    obtain ⟨_, _, _, _, _, effect, _⟩ := head.lowered
    obtain ⟨bytes, field, update⟩ := effect.output
    have length : index < workSchedule.length := by simpa only [work_count] using inside
    rw [← List.getElem_cons_drop length, List.take_succ_cons]
    exact .cons bytes field (update ▸ ih)

/-- Starting after both native swaps, the complete linked field-call body
returns the next projective points in the current caller frame. -/
theorem work_round {base : BitVec 64} {s : Arm64.State} {previous bit : Bool}
    {starting : FieldImage}
    (selected : fieldImage s.mem s.sp = starting.swap (previous != bit))
    (pc : s.pc = base + BitVec.ofNat 64 (fieldPC 0)) (ready : WorkReady base s) :
    ∃ out, WorkCalls base 0 18 s out ∧ WorkReady base out ∧ out.pc = base + 476#64 ∧
      project (fieldImage out.mem out.sp).residues bit =
        ladderStep (starting.residues .u) bit (project starting.residues previous) ∧
      (fieldImage out.mem out.sp).residues .u = starting.residues .u := by
  obtain ⟨out, calls, resources, finalPC⟩ := invoke_work_chain base 18 0 (by decide) s pc ready
  have transcript : WorkTranscript workSchedule (starting.swap (previous != bit))
      (fieldImage out.mem out.sp) := by
    have work := calls.transcript
    rw [selected, List.drop_zero, ← work_count, List.take_length] at work
    exact work
  have math := transcript.ladder_step
  exact ⟨out, calls, resources, finalPC, math.1, math.2⟩

end Crypto.X25519.Ladder.ARM64
