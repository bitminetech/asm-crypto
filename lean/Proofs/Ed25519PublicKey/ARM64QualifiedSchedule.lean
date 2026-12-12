import Proofs.Ed25519PublicKey.ARM64QualifiedExpand
import Proofs.Ed25519PublicKey.ARM64QualifiedPoints

namespace Crypto.Ed25519.PublicKey.ARM64.Qualified

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.ARM64.Linked (Operation PureOperation)
open PointEncode.ARM64 (scalarFPCRNeutral WritesInside operation_frame)
open Crypto.SHA512Final.ARM64 (FramedSchedule MachineState)
open Crypto.X25519.Invert.ARM64 (variableShift skipProduct)

def Neutral (op : Instr) : Prop := scalarFPCRNeutral op = true ∨ op = .nop

private theorem rootScalar (base : Word) (pc : Word) (op : Instr)
    (decoded : (program base).fetch pc = some op) : Neutral op := by
  have checked : ((List.range (program base).code.length).all fun offset =>
      (((program base).readWordOff offset).bind Arm64.decode).all
        (fun op => scalarFPCRNeutral op || decide (op = .nop))) = true := by
    change ((List.range (program 0#64).code.length).all fun offset =>
      (((program 0#64).readWordOff offset).bind Arm64.decode).all
        (fun op => scalarFPCRNeutral op || decide (op = .nop))) = true
    decide +kernel
  unfold Program.fetch at decoded
  split at decoded
  · contradiction
  let off := (pc - base).toNat
  have bound : off < (program base).code.length := by
    by_contra! large
    have empty : (program base).code.drop off = [] := List.drop_eq_nil_iff.mpr large
    change (((program base).readWordOff off).bind Arm64.decode) = some op at decoded
    unfold Program.readWordOff at decoded
    split at decoded
    · contradiction
    change (match (program base).code.drop off with
      | a :: b :: c :: d :: _ => some (d ++ c ++ b ++ a)
      | _ => none).bind Arm64.decode = some op at decoded
    rw [empty] at decoded
    contradiction
  have t := List.all_eq_true.mp checked off (List.mem_range.mpr bound)
  change (((program base).readWordOff off).bind Arm64.decode) = some op at decoded
  rw [decoded] at t
  simpa [Neutral] using t

/-- A native path whose events are observed on the original scheduled processor. -/
inductive Scheduled {sc : BorrowScope} (env : BorrowEnvironment sc (fun _ => True)) :
    Nat → State → List InstructionObservation → State → Prop where
  | nil (tick : Nat) (s : State) : Scheduled env tick s [] s
  | step {tick s out events} {op : Instr} {image : Program}
      (form : Operation op) (neutral : Neutral op)
      (live : (env.advance tick s).status = .Running)
      (fetch : image.fetchMem (env.advance tick s).mem (env.advance tick s).pc = some op)
      (global : GlobalTail (execute op (env.advance tick s)) = GlobalTail (env.advance tick s))
      (safe : ¬DataRace (observedAccessEvent (instructionObservation op (env.advance tick s))) (env.event tick s))
      (tail : Scheduled env (tick + 1) (execute op (env.advance tick s)) events out) :
      Scheduled env tick s (instructionObservation op (env.advance tick s) :: events) out

theorem Scheduled.append {sc : BorrowScope} {env : BorrowEnvironment sc (fun _ => True)}
    {tick s middle out front back} (a : Scheduled env tick s front middle)
    (b : Scheduled env (tick + front.length) middle back out) :
    Scheduled env tick s (front ++ back) out := by
  induction a with
  | nil => simpa using b
  | step form neutral live fetch global safe _ ih =>
    exact .step form neutral live fetch global safe (ih (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using b))

private theorem classifyExpand {op : Instr} (allowed : linkedInstruction op = true) :
    Operation op ∧ scalarFPCRNeutral op = true := by
  simp only [linkedInstruction, Bool.or_eq_true] at allowed
  rcases allowed with loc | control
  · exact ⟨.localStep loc, by simp [scalarFPCRNeutral, loc]⟩
  cases op with
  | bl d => exact ⟨.call d, by simp [scalarFPCRNeutral]⟩
  | _ =>
    simp only [linkedControl, decide_eq_true_eq] at control
    rcases control with mask | shift | skip
    all_goals first | rw [mask] | rw [shift] | rw [skip]
    · exact ⟨.pure (PureOperation.variableShiftRight64 _ _ _), by decide⟩
    · exact ⟨.pure (PureOperation.variableShiftRight64 _ _ _), by decide⟩
    · exact ⟨.pure (PureOperation.testBit _ _ _ _ _), by decide⟩

theorem Scheduled.ofExpand {sc : BorrowScope} {env : BorrowEnvironment sc (fun _ => True)}
    {tick} {s out : MachineState} {events} (a : FramedSchedule env tick s events out) :
    Scheduled env tick s.cpu events out.cpu := by
  induction a with
  | nil => exact .nil _ _
  | step form live _ fetch global safe _ ih =>
    exact .step (classifyExpand form).1 (.inl (classifyExpand form).2) live fetch global safe ih

theorem Scheduled.ofMul {base : Word} {child parent : BorrowScope}
    (inside : PointEncode.ARM64.IncludedScope child parent)
    (env : BorrowEnvironment parent (fun _ => True)) (offset : Nat) {tick s out events}
    (run : Crypto.ARM64.Linked.LinkedSchedule (PointMul.ARM64.image base)
      (inside.environment env offset) tick s events out) :
    Scheduled env (offset + tick) s events out := by
  induction run with
  | nil => exact .nil _ _
  | @step tick s out op routine events form live dec fetch global safe _ ih =>
    have neutral := PointEncode.ARM64.scalarOfFetch (PointMul.ARM64.linkedScalar base routine) dec
    exact .step form (.inl neutral) live fetch global safe (by simpa only [Nat.add_assoc] using ih)

theorem Scheduled.ofEncode {base : Word} {child parent : BorrowScope}
    (inside : PointEncode.ARM64.IncludedScope child parent)
    (env : BorrowEnvironment parent (fun _ => True)) (offset : Nat) {tick s out events}
    (run : PointEncode.ARM64.NativePath base (inside.environment env offset) tick s events out) :
    Scheduled env (offset + tick) s events out := by
  induction run with
  | nil => exact .nil _ _
  | step chosen form neutral live fetch global safe _ ih =>
    exact .step form (.inl neutral) live fetch global safe (by simpa only [Nat.add_assoc] using ih)

theorem Scheduled.ofWrapper {base : Word} {sc : BorrowScope}
    {env : BorrowEnvironment sc (fun _ => True)} {tick s out events}
    (run : Crypto.ARM64.Linked.LinkedSchedule (rootImage base) env tick s events out) :
    Scheduled env tick s events out := by
  induction run with
  | nil => exact .nil _ _
  | step form live decode fetch global safe _ ih =>
    exact .step form (rootScalar base _ _ decode) live fetch global safe ih

theorem Scheduled.keepsCells {sc : BorrowScope} {env : BorrowEnvironment sc (fun _ => True)}
    {tick s out events} (run : Scheduled env tick s events out) (p : Word) (held : sc.protected p)
    (untouched : ∀ event ∈ events, ¬(observedAccessEvent event).writes p) :
    out.mem.cells p = s.mem.cells p := by
  induction run with
  | nil => rfl
  | @step tick start out rest op image form _ _ _ _ _ _ ih =>
    let advanced := env.advance tick start
    let footprint : BorrowScope := ⟨fun _ => False, fun q => q ≠ p⟩
    have bounded : WritesInside footprint op advanced := by
      intro a present mark i fits eq
      exact untouched _ List.mem_cons_self ⟨a, present, mark, i, fits, eq.symm⟩
    have localFrame : (execute op advanced).mem.cells p = advanced.mem.cells p := by
      cases form with
      | localStep permitted => exact operation_frame footprint op advanced (.localStep permitted) bounded p (by simp [footprint])
      | call => rfl
      | pure effect => rw [effect.keepsMemory]
    exact (ih (fun ev found => untouched ev (List.mem_cons_of_mem _ found))).trans
      (localFrame.trans (env.cells tick start trivial p held).symm)

theorem Scheduled.keepsGrants {sc : BorrowScope} {env : BorrowEnvironment sc (fun _ => True)}
    {tick s out events} (run : Scheduled env tick s events out) (p : Word) (held : sc.protected p) :
    out.mem.perm p = s.mem.perm p ∧
      (s.mem.canRead p 1 = true → out.mem.canRead p 1 = true) := by
  induction run with
  | nil => exact ⟨rfl, id⟩
  | @step tick start out rest op image form _ _ _ _ _ _ ih =>
    let advanced := env.advance tick start
    have cells := env.cells tick start trivial p held
    have same : CellsOnRange advanced.mem start.mem p 1 := by
      intro j small
      have zero : j = 0 := by omega
      subst j
      simpa only [BitVec.add_zero] using cells.symm
    have read := canRead_cells_eq _ _ _ _ same
    have perm := congrArg (fun c : Option (Option Perm × BitVec 8) =>
      match c with | some (some p, _) => some p.rwx | _ => none) cells.symm
    have localPerm : (execute op advanced).mem.perm p = advanced.mem.perm p := by
      cases form with
      | localStep allowed => exact Crypto.Poly1305.ARM64.local_permissions _ allowed advanced p
      | call => rfl
      | pure effect => rw [effect.keepsMemory]
    have localRead (granted : advanced.mem.canRead p 1 = true) :
        (execute op advanced).mem.canRead p 1 = true := by
      cases form with
      | localStep allowed => exact Crypto.Poly1305.ARM64.local_keeps_read _ allowed _ _ _ granted
      | call => exact granted
      | pure effect => simpa only [effect.keepsMemory] using granted
    exact ⟨ih.1.trans (localPerm.trans perm), fun grant => ih.2 (localRead (read.trans grant))⟩

private theorem fetchAgrees {a b : Program} {m : Arm64.Memory} {pc : Word} {i j : Instr}
    (left : a.fetchMem m pc = some i) (right : b.fetchMem m pc = some j) : i = j := by
  unfold Program.fetchMem at left right
  split at left
  · contradiction
  split at right
  · contradiction
  split at left
  · contradiction
  split at right
  · contradiction
  split at left
  · contradiction
  split at right
  · contradiction
  exact Option.some.inj (left.symm.trans right)

theorem Scheduled.deterministic {sc : BorrowScope} {env : BorrowEnvironment sc (fun _ => True)}
    {tick s out a b} (left : Scheduled env tick s a out)
    {other : State} (right : Scheduled env tick s b other) (length : a.length = b.length) :
    out = other ∧ a = b := by
  induction left generalizing b other with
  | nil =>
    cases right with
    | nil => exact ⟨rfl, rfl⟩
    | step => simp at length
  | step _ _ _ fetch _ _ _ ih =>
    cases right with
    | nil => simp at length
    | step _ _ _ next _ _ suffix =>
      have same := fetchAgrees fetch next
      cases same
      have ⟨h, trace⟩ := ih suffix (by simpa using length)
      exact ⟨h, congrArg (List.cons _) trace⟩

end Crypto.Ed25519.PublicKey.ARM64.Qualified
