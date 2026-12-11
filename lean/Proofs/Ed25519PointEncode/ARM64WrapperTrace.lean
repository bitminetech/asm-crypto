import Proofs.Ed25519PointEncode.ARM64StageResult

namespace Crypto.Ed25519.PointEncode.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (Replay fragment_replay)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

theorem pureObserved {base : Word} (c : Invocation base) (op : Instr) (s : State)
    (offset : Nat) (pc : s.pc = base + BitVec.ofNat 64 offset) (inside : offset + 4 ≤ 168)
    (silent : dataAccesses op s = []) :
    CallAccess (borrow base c.cpu) (observedAccessEvent (instructionObservation op s)) := by
  refine ⟨?_, ?_, fun _ h => h.elim, fun _ h => h.elim⟩
  · rintro p (⟨i, small, rfl⟩ | ⟨a, used, _, _, _, _⟩)
    · change (borrow base c.cpu).protected (s.pc + BitVec.ofNat 64 i)
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      have count : offset + i < (encoderRegion base).bytes := by
        change offset + i < 168
        omega
      exact .inl (.inl (caller_region_contains_offset (encoderRegion base) c.encoderFits (offset + i) count))
    · change a ∈ dataAccesses op s at used
      simp [silent] at used
  · rintro _ ⟨a, used, _, _, _, _⟩
    change a ∈ dataAccesses op s at used
    simp [silent] at used

theorem argumentTrace {base : Word} (c : Invocation base) {s out : State}
    {ops : List Instr} {obs : List InstructionObservation}
    (run : Replay (image base) s ops obs out)
    (silent : ∀ i ∈ ops, ∀ state, dataAccesses i state = [])
    (straight : ∀ i ∈ ops, ∀ state, (execute i state).pc = state.pc + 4#64)
    (off : Nat) (pc : s.pc = base + BitVec.ofNat 64 off) (inside : off + 4 * ops.length ≤ 168) :
    ∀ event ∈ obs, CallAccess (borrow base c.cpu) (observedAccessEvent event) := by
  induction run generalizing off with
  | nil => simp
  | @step s out op ops rest _ _ _ _ ih =>
    intro event hit
    rcases List.mem_cons.mp hit with rfl | later
    · exact pureObserved c op s off pc (by simp only [List.length_cons] at inside; omega)
        (silent op List.mem_cons_self s)
    · have next : (execute op s).pc = base + BitVec.ofNat 64 (off + 4) := by
        rw [straight op List.mem_cons_self s, pc, BitVec.ofNat_add, BitVec.add_assoc]
      exact ih (fun i h => silent i (List.mem_cons_of_mem _ h))
        (fun i h => straight i (List.mem_cons_of_mem _ h)) (off + 4) next
        (by simp only [List.length_cons] at inside; omega) _ later

theorem argsArePure (kind : FieldStage) {op : Instr} (used : op ∈ kind.args) (s : State) :
    dataAccesses op s = [] ∧ (execute op s).pc = s.pc + 4#64 := by
  cases kind <;> simp only [FieldStage.args, mulXArgs, mulYArgs, freezeXArgs, freezeYArgs,
    List.mem_cons, List.not_mem_nil, or_false] at used
  all_goals rcases used with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

theorem fieldArgumentOwnership {base : Word} {c : Invocation base} {s out : State} {stage : FieldStage}
    (pre : FieldTail c s stage) {seen : List InstructionObservation}
    (run : Replay (image base) s stage.args seen out) :
    ∀ event ∈ seen, CallAccess (borrow base c.cpu) (observedAccessEvent event) := by
  exact argumentTrace c run (fun _ used state => (argsArePure stage used state).1)
    (fun _ used state => (argsArePure stage used state).2) stage.start pre.pc (by cases stage <;> decide)

theorem fieldOwnedSerial {base : Word} {c : Invocation base} {s : State} {stage : FieldStage}
    (pre : FieldTail c s stage) :
    ∃ seen, Crypto.ARM64.Linked.LinkedExecution (fun _ : Unit => image base) s seen (stage.enter s) ∧
      seen.length = stage.args.length + 1 ∧
      seen = decodedEvents stage.args s ++
        [instructionObservation (.bl stage.displacement) (runDecoded stage.args s)] ∧
      ∀ ev ∈ seen, CallAccess (borrow base c.cpu) (observedAccessEvent ev) := by
  obtain ⟨argsSeen, argsRun, branchRun, branchPC⟩ := fieldPrefixReplay pre
  have args := Crypto.ARM64.Linked.replay_linked (imageAt := fun _ : Unit => image base) (routine := ()) argsRun
    (Crypto.Poly1305.ARM64.checkStraightLine_permitted stage.decoded.1)
  have branch := branchLinked branchRun
  let ev := instructionObservation (.bl stage.displacement) (runDecoded stage.args s)
  have owned : ∀ e ∈ argsSeen ++ [ev], CallAccess (borrow base c.cpu) (observedAccessEvent e) := by
    intro e member
    rcases List.mem_append.mp member with localStep | branch
    · exact fieldArgumentOwnership pre argsRun e localStep
    · rw [List.mem_singleton.mp branch]
      exact pureObserved c _ _ _ branchPC (by cases stage <;> decide) rfl
  exact ⟨_, args.append branch, by rw [List.length_append, argsRun.event_count]; rfl,
    by rw [argsRun.decoded_events], owned⟩

end Crypto.Ed25519.PointEncode.ARM64
