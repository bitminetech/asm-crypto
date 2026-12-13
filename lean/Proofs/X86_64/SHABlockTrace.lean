import Proofs.X86_64.SHAObserved

namespace Crypto.X86_64.SHA

open X86
open Crypto.ARM64.Imported (DataAccess InstructionObservation)

inductive ObservedSteps (base : Val) : List Instr → Cpu → Cpu → List Event → Prop where
  | done (s : Cpu) : ObservedSteps base [] s s []
  | step {i code s mid out a events}
      (fetched : fetch base s = some i) (executed : stepLoaded base s = some mid)
      (accesses : accessTrace i s = some a) (rest : ObservedSteps base code mid out events) :
      ObservedSteps base (i :: code) s out (Event.of i s mid a :: events)

theorem LoadedSteps.observeCompression {base code s out} (run : LoadedSteps base code s out)
    (allowed : code.all (fun i => blockOp i.op) = true) :
    ∃ events, ObservedSteps base code s out events := by
  induction run with
  | nil => exact ⟨[], .done _⟩
  | @cons i rest s mid out fetched executed _ ih =>
    have form : blockOp i.op = true ∧ rest.all (fun i => blockOp i.op) = true := by
      simpa only [List.all_cons, Bool.and_eq_true] using allowed
    obtain ⟨tail, obs⟩ := ih form.2
    have modeled : ∃ a, accessTrace i s = some a := by
      rcases i with ⟨op,len⟩
      have legal : blockOp op = true := form.1
      cases op <;> simp only [blockOp, Bool.false_eq_true] at legal
      all_goals exact ⟨_, rfl⟩
    obtain ⟨a, data⟩ := modeled
    exact ⟨_, .step fetched executed data obs⟩

private def noSegment (i : Instr) : Bool :=
  match i.op with
  | .vload _ _ ea => ea.seg.isNone
  | _ => true

private theorem access_agrees (i : Instr) (s t : Cpu)
    (form : blockOp i.op = true) (unsegmented : noSegment i = true)
    (rip : s.rip = t.rip) (regs : s.regs = t.regs) :
    accessTrace i s = accessTrace i t := by
  rcases i with ⟨op,len⟩
  change blockOp op = true at form
  cases op <;> simp only [blockOp, Bool.false_eq_true] at form
  case vload k dst addr =>
    have plain : addr.seg = none := Option.isNone_iff_eq_none.mp unsegmented
    simp only [accessTrace, rip, Ea.addr_of_no_seg _ _ _ plain, Ea.offset, regs]
  all_goals rfl

theorem compression_trace_equal {base code s t out other x y}
    (left : ObservedSteps base code s out x) (right : ObservedSteps base code t other y)
    (allowed : code.all (fun i => blockOp i.op) = true) (unsegmented : code.all noSegment = true)
    (rip : s.rip = t.rip) (regs : s.regs = t.regs)
    (align : (s.regs.get .rax).toNat % 16 = 0) : x = y := by
  induction left generalizing t other y with
  | done => cases right; rfl
  | @step i code s mid out a xs leftFetch leftRun leftData leftRest ih =>
    cases right with
    | @step _ _ t next _ b ys rightFetch rightRun rightData rightRest =>
      have form : blockOp i.op = true ∧ code.all (fun i => blockOp i.op) = true := by
        simpa only [List.all_cons, Bool.and_eq_true] using allowed
      have live (p v : Cpu) (f : fetch base p = some i) (executed : stepLoaded base p = some v) :
          p.stopped = false ∧ X86.step i p = v := by
        cases check : p.stopped
        · exact ⟨rfl, by simpa [stepLoaded, check, f] using executed⟩
        · simp [stepLoaded, check, guard] at executed
      obtain ⟨sl, rfl⟩ := live s mid leftFetch leftRun
      obtain ⟨tl, rfl⟩ := live t next rightFetch rightRun
      have simple : noSegment i = true ∧ code.all noSegment = true := by
        simpa only [List.all_cons, Bool.and_eq_true] using unsegmented
      have aa := access_agrees i s t form.1 simple.1 rip regs
      have sameBytes : a = b := Option.some.inj (leftData.symm.trans (aa.trans rightData))
      have l := block_op_step i.op i.len s sl align form.1
      have r := block_op_step i.op i.len t tl (by rw [← regs]; exact align) form.1
      have ripNext := l.2.2.2.trans ((congrArg (fun q : Val => q + BitVec.ofNat 64 i.len) rip).trans r.2.2.2.symm)
      have regsNext := l.2.1.trans (regs.trans r.2.1.symm)
      refine congrArg₂ List.cons ?_ (ih rightRest form.2 simple.2 ripNext regsNext (by rw [l.2.1]; exact align))
      simp only [Event.of, rip, ripNext, regs, regsNext, sameBytes]

theorem compression_trace_noninterference {base s t out other}
    (left : LoadedSteps base compressionInstructions s out) (right : LoadedSteps base compressionInstructions t other)
    (rip : s.rip = t.rip) (regs : s.regs = t.regs)
    (align : (s.regs.get .rax).toNat % 16 = 0) :
    ∃ events,
      ObservedSteps base compressionInstructions s out events ∧
      ObservedSteps base compressionInstructions t other events := by
  obtain ⟨x, lx⟩ := left.observeCompression block_op_allowed
  obtain ⟨y, ry⟩ := right.observeCompression block_op_allowed
  have plain : compressionInstructions.all noSegment = true := by decide +kernel
  rw [← compression_trace_equal lx ry block_op_allowed plain rip regs align] at ry
  exact ⟨x,lx,ry⟩

end Crypto.X86_64.SHA
