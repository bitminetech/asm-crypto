import Proofs.Ed25519PointEncode.ARM64PowerPaired

namespace Crypto.Ed25519.PointEncode.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64 (PublicRegisters call_observation_public)
open Crypto.BlsFp2SignBit.ARM64.StandardCall (stationary)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

private theorem argumentStack (stage : FieldStage) {op : Instr} (used : op ∈ stage.args) (s : State) :
    (execute op s).sp = s.sp := by
  cases stage <;> simp only [FieldStage.args, mulXArgs, mulYArgs, freezeXArgs, freezeYArgs,
    List.mem_cons, List.not_mem_nil, or_false] at used
  all_goals rcases used with rfl | rfl | rfl <;> rfl

theorem fieldSetupPaired {base : Word} {c d : Invocation base} (sameInputs : SamePublic c d)
    {s t : State} {stage : FieldStage} (left : FieldTail c s stage) (right : FieldTail d t stage)
    (tick : Nat) :
    ∃ seen, NativePath base (stationary (borrow base c.cpu)) tick s seen (stage.enter s) ∧
      NativePath base (stationary (borrow base d.cpu)) tick t seen (stage.enter t) ∧
      (∀ e ∈ seen, CallAccess (borrow base c.cpu) (observedAccessEvent e)) ∧
      (∀ e ∈ seen, CallAccess (borrow base d.cpu) (observedAccessEvent e)) := by
  obtain ⟨xs, x, _, xEvents, xOwned⟩ := fieldOwnedSerial left
  obtain ⟨ys, y, _, yEvents, yOwned⟩ := fieldOwnedSerial right
  have sp := left.stack.trans ((congrArg (· - 192#64) sameInputs.stack).trans right.stack.symm)
  have same := quietTracePublic (left.pc.trans right.pc.symm) sp
    (fun _ found u => (argsArePure stage found u).1)
    (fun _ found u => ⟨(argsArePure stage found u).2, argumentStack stage found u⟩)
  obtain ⟨_, _, _, leftPC⟩ := fieldPrefixReplay left
  obtain ⟨_, _, _, rightPC⟩ := fieldPrefixReplay right
  have argSP (u : State) : (runDecoded stage.args u).sp = u.sp := (stage.arguments u).2.2.2.2.1
  have branch := call_observation_public stage.displacement (leftPC.trans rightPC.symm)
    ((argSP s).trans (sp.trans (argSP t).symm))
  have identical : xs = ys := by rw [xEvents, yEvents, same, branch]
  exact ⟨xs, NativePath.fromSerial (fun _ => Executable.wrapper) x xOwned tick,
    identical.symm ▸ NativePath.fromSerial (fun _ => Executable.wrapper) y yOwned tick,
    xOwned, identical.symm ▸ yOwned⟩

private theorem multiplyPublic {base : Word} {c d : Invocation base} (sameInputs : SamePublic c d)
    {s t : State} (x : Bool) (left : FieldTail c s (multiplyStage x)) (right : FieldTail d t (multiplyStage x)) :
    PublicRegisters Crypto.Ed25519.FeMul.ARM64.initialArgs ((multiplyStage x).enter s) ((multiplyStage x).enter t) := by
  obtain ⟨pc, sp, a0, a1, lr⟩ := fieldPublic sameInputs left right
  have parentSP := left.stack.trans ((congrArg (· - 192#64) sameInputs.stack).trans right.stack.symm)
  have a2 : ((multiplyStage x).enter s).readReg64 .x2 = ((multiplyStage x).enter t).readReg64 .x2 := by
    cases x
    · change ((.multiplyY : FieldStage).enter s).readReg64 .x2 = ((.multiplyY : FieldStage).enter t).readReg64 .x2
      rw [multiplyY_destination, multiplyY_destination, parentSP]
    · change ((.multiplyX : FieldStage).enter s).readReg64 .x2 = ((.multiplyX : FieldStage).enter t).readReg64 .x2
      rw [multiplyX_destination, multiplyX_destination, parentSP]
  refine ⟨pc, sp, fun r present => ?_⟩
  simp only [Crypto.Ed25519.FeMul.ARM64.initialArgs, List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl
  exacts [a0, a1, a2, lr]

private theorem freezePublic {base : Word} {c d : Invocation base} (sameInputs : SamePublic c d)
    {s t : State} (x : Bool) (left : FieldTail c s (freezeStage x)) (right : FieldTail d t (freezeStage x)) :
    PublicRegisters Crypto.Ed25519.Freeze.ARM64.publicArgs ((freezeStage x).enter s) ((freezeStage x).enter t) := by
  obtain ⟨pc, sp, a0, a1, lr⟩ := fieldPublic sameInputs left right
  refine ⟨pc, sp, fun r present => ?_⟩
  simp only [Crypto.Ed25519.Freeze.ARM64.publicArgs, List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl
  exacts [a0, a1, lr]

private theorem saveHeld {base : Word} (c : Invocation base) (p : Word)
    (inside : (saveRegion c.cpu).Contains p) : (borrow base c.cpu).protected p :=
  .inr (.inl (slice_inside c.stackValid (by decide : 352 + 96 ≤ 448) (by decide) p inside))

private theorem pastLocal {base : Word} (c : Invocation base) {p : Word}
    (saved : (saveRegion c.cpu).Contains p) {off bytes : Nat}
    (valid : off + bytes ≤ 448) (positive : 0 < bytes) (safe : off + bytes ≤ 352) :
    ¬(slice (stackRegion c.cpu) off bytes).Contains p :=
  fun hit => disjointSlices c.stackValid valid (by decide : 352 + 96 ≤ 448)
    positive (by decide) safe p ⟨hit, saved⟩

private theorem savedMulFrame {base : Word} {c : Invocation base} {s out : State}
    (x : Bool) (pre : FieldTail c s (multiplyStage x))
    (preserves : ∀ p, (borrow base c.cpu).protected p →
      ¬(Crypto.Ed25519.FeMul.ARM64.mulScope (multiplyRegion base).base (childMultiply x pre).cpu).exclusive p →
      out.mem.cells p = s.mem.cells p) : SameCellsOn (saveRegion c.cpu).Contains out.mem s.mem := by
  intro p saved
  apply preserves p (saveHeld c p saved)
  rw [mulWrites x pre]
  refine not_or.mpr ⟨?_, pastLocal c saved (by decide : 192 + 64 ≤ 448) (by decide) (by decide)⟩
  cases x
  · exact pastLocal c saved (by decide : 320 + 32 ≤ 448) (by decide) (by decide)
  · exact pastLocal c saved (by decide : 288 + 32 ≤ 448) (by decide) (by decide)

private theorem savedFreezeFrame {base : Word} {c : Invocation base} {s out : State}
    (x : Bool) (pre : FieldTail c s (freezeStage x))
    (preserves : ∀ p, (borrow base c.cpu).protected p →
      ¬(Crypto.Ed25519.Freeze.ARM64.Standard.freezeScope (freezeRegion base).base (childFreeze x pre).cpu).exclusive p →
      out.mem.cells p = s.mem.cells p) : SameCellsOn (saveRegion c.cpu).Contains out.mem s.mem := by
  intro p saved
  apply preserves p (saveHeld c p saved)
  rw [freezeWrites x pre]
  cases x
  · exact pastLocal c saved (by decide : 288 + 32 ≤ 448) (by decide) (by decide)
  · exact pastLocal c saved (by decide : 256 + 32 ≤ 448) (by decide) (by decide)

theorem multiplyPaired {base : Word} {c d : Invocation base} (sameInputs : SamePublic c d)
    {s t : State} (x : Bool) (left : FieldTail c s (multiplyStage x)) (right : FieldTail d t (multiplyStage x))
    (tick : Nat) :
    ∃ u v seen, NativePath base (stationary (borrow base c.cpu)) tick s seen u ∧
      NativePath base (stationary (borrow base d.cpu)) tick t seen v ∧
      EncoderTail c u ((multiplyStage x).site + 4) ∧ EncoderTail d v ((multiplyStage x).site + 4) ∧
      SameCellsOn (saveRegion c.cpu).Contains u.mem s.mem ∧ SameCellsOn (saveRegion d.cpu).Contains v.mem t.mem ∧
      (∀ e ∈ seen, CallAccess (borrow base c.cpu) (observedAccessEvent e)) ∧
      (∀ e ∈ seen, CallAccess (borrow base d.cpu) (observedAccessEvent e)) := by
  obtain ⟨args, preC, preD, preOwnC, preOwnD⟩ := fieldSetupPaired sameInputs left right tick
  obtain ⟨u, xs, replayC, runC, _, _, tailC, ownedC, frameC⟩ :=
    multiplyChildPath x left (stationary (borrow base c.cpu)) (tick + args.length)
  obtain ⟨v, ys, replayD, runD, _, _, tailD, ownedD, frameD⟩ :=
    multiplyChildPath x right (stationary (borrow base d.cpu)) (tick + args.length)
  have trace := Crypto.Ed25519.FeMul.ARM64.public_trace replayC replayD (multiplyPublic sameInputs x left right)
  subst ys
  exact ⟨u, v, args ++ xs, preC.append runC, preD.append runD, tailC, tailD,
    savedMulFrame x left frameC, savedMulFrame x right frameD,
    ownership_append preOwnC ownedC, ownership_append preOwnD ownedD⟩

theorem freezePaired {base : Word} {c d : Invocation base} (sameInputs : SamePublic c d)
    {s t : State} (x : Bool) (left : FieldTail c s (freezeStage x)) (right : FieldTail d t (freezeStage x))
    (tick : Nat) :
    ∃ u v seen, NativePath base (stationary (borrow base c.cpu)) tick s seen u ∧
      NativePath base (stationary (borrow base d.cpu)) tick t seen v ∧
      EncoderTail c u ((freezeStage x).site + 4) ∧ EncoderTail d v ((freezeStage x).site + 4) ∧
      u.readReg64 .x0 = 0#64 ∧ v.readReg64 .x0 = 0#64 ∧
      SameCellsOn (saveRegion c.cpu).Contains u.mem s.mem ∧ SameCellsOn (saveRegion d.cpu).Contains v.mem t.mem ∧
      (∀ e ∈ seen, CallAccess (borrow base c.cpu) (observedAccessEvent e)) ∧
      (∀ e ∈ seen, CallAccess (borrow base d.cpu) (observedAccessEvent e)) := by
  obtain ⟨args, preC, preD, preOwnC, preOwnD⟩ := fieldSetupPaired sameInputs left right tick
  obtain ⟨u, xs, replayC, runC, _, resultC, _, tailC, ownedC, frameC⟩ :=
    freezeChildPath x left (stationary (borrow base c.cpu)) (tick + args.length)
  obtain ⟨v, ys, replayD, runD, _, resultD, _, tailD, ownedD, frameD⟩ :=
    freezeChildPath x right (stationary (borrow base d.cpu)) (tick + args.length)
  have trace := Crypto.Ed25519.Freeze.ARM64.public_trace replayC replayD (freezePublic sameInputs x left right)
  subst ys
  exact ⟨u, v, args ++ xs, preC.append runC, preD.append runD, tailC, tailD, resultC.status, resultD.status,
    savedFreezeFrame x left frameC, savedFreezeFrame x right frameD,
    ownership_append preOwnC ownedC, ownership_append preOwnD ownedD⟩

end Crypto.Ed25519.PointEncode.ARM64
