import Proofs.Ed25519Sign.ARM64PointEncode
import Proofs.Ed25519PublicKey.ARM64QualifiedEncodePaired
import Proofs.Ed25519Sign.ARM64Schedule

namespace Crypto.Ed25519.Sign.ARM64.Encode

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Ed25519.PointEncode.ARM64 (Invocation NativePath SamePublic borrow ReferenceResult instructionBound
  serial_reference serialPaired)
open Crypto.BlsFp2SignBit.ARM64.StandardCall (stationary)
open Crypto.ChaCha20.ARM64 (execute)

private theorem fetch_det {a b : Program} {s : State} {x y : Instr}
    (h : a.fetchMem s.mem s.pc = some x) (g : b.fetchMem s.mem s.pc = some y) : x = y := by
  unfold Program.fetchMem at h g
  split at h
  · contradiction
  split at g
  · contradiction
  split at h
  · contradiction
  split at g
  · contradiction
  split at h
  · contradiction
  split at g
  · contradiction
  exact Option.some.inj (h.symm.trans g)

private theorem stationary_unique {base : BitVec 64} {scope : BorrowScope}
    {tick s e f out other stop}
    (a : NativePath base (stationary scope) tick s e out)
    (b : NativePath base (stationary scope) tick s f other)
    (ownsA : ∀ ev ∈ e, CallAccess scope (observedAccessEvent ev))
    (ownsB : ∀ ev ∈ f, CallAccess scope (observedAccessEvent ev))
    (finishA : out.pc = stop) (finishB : other.pc = stop)
    (outside : ¬ scope.protected stop) : e = f ∧ out = other := by
  induction a generalizing f other with
  | nil =>
    cases b with
    | nil => exact ⟨rfl, rfl⟩
    | step _ _ _ _ _ _ _ _ =>
      exact (outside (finishA ▸ (ownsB _ List.mem_cons_self).1 _ (.inl ⟨0, by decide, by simp [stationary, instructionObservation]⟩))).elim
  | @step tick s out op prog seen selected allowed scalar live fetched global safe tail ih =>
    cases b with
    | nil =>
      exact (outside (finishB ▸ (ownsA _ List.mem_cons_self).1 _ (.inl ⟨0, by decide, by simp [stationary, instructionObservation]⟩))).elim
    | step _ _ _ _ fetchedB _ _ rest =>
      have opEq := fetch_det fetched fetchedB
      cases opEq
      obtain ⟨rfl, rfl⟩ := ih rest (fun ev hit => ownsA ev (List.mem_cons_of_mem _ hit))
        (fun ev hit => ownsB ev (List.mem_cons_of_mem _ hit)) finishA finishB
      exact ⟨rfl, rfl⟩

structure Ownership (base : BitVec 64) (cpu : State) (scope : BorrowScope) : Prop where
  protectedBytes : ∀ p, (borrow base cpu).protected p → scope.protected p
  exclusiveBytes : ∀ p, (borrow base cpu).exclusive p → scope.exclusive p

private theorem promote {base : BitVec 64} {child parent : BorrowScope}
    (inside : ∀ p, child.protected p → parent.protected p)
    (exclusive : ∀ p, child.exclusive p → parent.exclusive p)
    {tick s out events} (trace : NativePath base (stationary child) tick s events out)
    (owned : ∀ e ∈ events, CallAccess child (observedAccessEvent e)) :
    NativePath base (stationary parent) tick s events out ∧
      ∀ e ∈ events, CallAccess parent (observedAccessEvent e) := by
  have access : ∀ e ∈ events, CallAccess parent (observedAccessEvent e) := by
    intro e seen
    obtain ⟨read, write, free, protection⟩ := owned e seen
    exact ⟨fun p hit => inside p (read p hit), fun p hit => exclusive p (write p hit), free, protection⟩
  refine ⟨?_, access⟩
  clear owned
  induction trace with
  | nil => exact .nil _ _
  | @step tick s out op prog seen selected allowed scalar live fetched global safe tail ih =>
    exact .step selected allowed scalar live fetched global
      (borrow_accesses_race_free parent _ _ (access _ List.mem_cons_self)
        ((stationary parent).accesses tick s trivial))
      (ih (fun e hit => access e (List.mem_cons_of_mem _ hit)))

private theorem toSignerSchedule {base : BitVec 64} {scope : BorrowScope}
    {env : BorrowEnvironment scope (fun _ => True)} {tick s out events}
    (run : NativePath base env tick s events out)
    (rights : ∀ e ∈ events, CallAccess scope (observedAccessEvent e)) (fpcr : BitVec 32) :
    Schedule env tick ⟨s, fpcr⟩ events ⟨out, fpcr⟩ := by
  induction run with
  | nil => exact .done _ _
  | step _ allowed _ live fetched global safe _ ih =>
    exact .step (.inl allowed) live fetched global (rights _ List.mem_cons_self) safe
      (ih (fun e h => rights e (List.mem_cons_of_mem _ h)))

open Crypto.Ed25519.PointEncode.ARM64 (outputRegion)
open Crypto.Ed25519.FePow.ARM64 (fieldAt field_eq_of_cells)

private theorem rebaseValue {base : BitVec 64} (c : Invocation base) {scope : BorrowScope}
    (owned : Ownership base c.cpu scope) (env : BorrowEnvironment scope (fun _ => True))
    (tick : Nat) {serial events}
    (trace : NativePath base (stationary (borrow base c.cpu)) 0 c.cpu events serial)
    (result : ReferenceResult c serial)
    (access : ∀ e ∈ events, CallAccess (borrow base c.cpu) (observedAccessEvent e)) :
    ∃ out, (∀ fpcr, Schedule env tick ⟨c.cpu, fpcr⟩ events ⟨out, fpcr⟩) ∧
      ReferenceResult c out ∧
      (∀ p, scope.protected p → ¬(borrow base c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p) := by
  obtain ⟨source, grants⟩ := promote owned.protectedBytes owned.exclusiveBytes trace access
  obtain ⟨actual, run, cpu, cells⟩ := source.rebase result.live grants env (tick := tick) c.cpu rfl (fun _ _ => rfl)
  have regs (r : Reg) : actual.readReg64 r = serial.readReg64 r := by
    rw [← projection_read64 actual, ← cpu, projection_read64]
  have abi : ModeledCPUABI c.cpu actual := by
    refine ⟨?_, (congrArg State.sp cpu).symm.trans result.sp, ?_, ?_, ?_⟩
    · funext i
      exact (regs _).trans (congrFun result.abi.nonvolatile i)
    · exact (congrArg State.vregs cpu).symm.trans result.abi.vectors
    · exact (congrArg State.fpsr cpu).symm.trans result.abi.fpsr
    · exact (congrArg State.tpidrEl0 cpu).symm.trans result.abi.threadPointer
  have output := field_eq_of_cells actual serial (outputRegion c.cpu).base (fun i =>
    (cells _ (.inr (owned.exclusiveBytes _ (.inr (caller_region_contains_offset _ c.outputFits i.val i.isLt))))).symm)
  have frame : ∀ p, scope.protected p → ¬(borrow base c.cpu).exclusive p →
      actual.mem.cells p = c.cpu.mem.cells p := by
    intro p held outside
    exact run.keepsCells (borrow base c.cpu).exclusive
      (fun e hit q writes => (access e hit).2.1 q writes) p held outside
  exact ⟨actual, toSignerSchedule run grants, ⟨output.trans result.encoding, (regs _).trans result.status,
    (congrArg State.status cpu).symm.trans result.live, (congrArg State.pc cpu).symm.trans result.returns,
    abi, abi.stack, fun i => (regs _).trans (result.saved i), fun p h => frame p (owned.protectedBytes p h)⟩, frame⟩

theorem scheduled_pair {base : BitVec 64} {c d : Invocation base}
    (same : SamePublic c d)
    (stopC : ¬(borrow base c.cpu).protected (c.cpu.readReg64 .lr))
    (stopD : ¬(borrow base d.cpu).protected (d.cpu.readReg64 .lr))
    {scopeC scopeD : BorrowScope} (ownedC : Ownership base c.cpu scopeC) (ownedD : Ownership base d.cpu scopeD)
    (envC : BorrowEnvironment scopeC (fun _ => True)) (envD : BorrowEnvironment scopeD (fun _ => True))
    (tick : Nat) :
    ∃ outC outD events, (∀ fpcr, Schedule envC tick ⟨c.cpu, fpcr⟩ events ⟨outC, fpcr⟩) ∧
      (∀ fpcr, Schedule envD tick ⟨d.cpu, fpcr⟩ events ⟨outD, fpcr⟩) ∧ events.length ≤ instructionBound ∧
      ReferenceResult c outC ∧ ReferenceResult d outD ∧
      (∀ p, scopeC.protected p → ¬(borrow base c.cpu).exclusive p → outC.mem.cells p = c.cpu.mem.cells p) ∧
      (∀ p, scopeD.protected p → ¬(borrow base d.cpu).exclusive p → outD.mem.cells p = d.cpu.mem.cells p) := by
  obtain ⟨outC, traceC, runC, boundC, valueC, accessC⟩ := serial_reference c
  obtain ⟨outD, traceD, runD, _, valueD, accessD⟩ := serial_reference d
  obtain ⟨_, _, common, pairC, pairD, returnedC, returnedD, pairAccessC, pairAccessD⟩ :=
    Crypto.Ed25519.PublicKey.ARM64.Qualified.encodePaired same (stationary _) (stationary _)
  have eqC := (stationary_unique runC pairC accessC pairAccessC valueC.returns returnedC.pc stopC).1
  have eqD := (stationary_unique runD pairD accessD pairAccessD valueD.returns returnedD.pc stopD).1
  obtain ⟨actualC, actualRunC, actualCValue, frameC⟩ := rebaseValue c ownedC envC tick runC valueC accessC
  obtain ⟨actualD, actualRunD, actualDValue, frameD⟩ := rebaseValue d ownedD envD tick runD valueD accessD
  exact ⟨actualC, actualD, common, eqC ▸ actualRunC, eqD ▸ actualRunD, eqC ▸ boundC,
    actualCValue, actualDValue, frameC, frameD⟩

#print axioms scheduled_pair

end Crypto.Ed25519.Sign.ARM64.Encode
