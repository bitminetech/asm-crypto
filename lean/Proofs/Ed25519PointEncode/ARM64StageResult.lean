import Proofs.Ed25519PointEncode.ARM64TailState

namespace Crypto.Ed25519.PointEncode.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.X25519.Add (fieldRegion)
open Crypto.Poly1305.ARM64 (Replay)

theorem multiplyChildPath {base : Word} {c : Invocation base} {s : State} (x : Bool)
    (pre : FieldTail c s (multiplyStage x)) (env : BorrowEnvironment (borrow base c.cpu) (fun _ => True))
    (tick : Nat) :
    ∃ out seen, Replay (Crypto.Ed25519.FeMul.ARM64.image (multiplyRegion base).base)
      ((multiplyStage x).enter s) Crypto.Ed25519.FeMul.ARM64.program seen
      (Crypto.Ed25519.FeMul.ARM64.Standard.run ((multiplyStage x).enter s)) ∧
      NativePath base env tick ((multiplyStage x).enter s) seen out ∧
      seen.length ≤ 152 ∧ Crypto.Ed25519.FeMul.ARM64.Standard.Result (childMultiply x pre) out ∧
      EncoderTail c out ((multiplyStage x).site + 4) ∧
      (∀ ev ∈ seen, CallAccess (borrow base c.cpu) (observedAccessEvent ev)) ∧
      ∀ p, (borrow base c.cpu).protected p →
        ¬(Crypto.Ed25519.FeMul.ARM64.mulScope (multiplyRegion base).base (childMultiply x pre).cpu).exclusive p →
        out.mem.cells p = s.mem.cells p := by
  obtain ⟨out, seen, serial, schedule, bound, value, owned⟩ :=
    runMultiply (childMultiply x pre) ((multiplyScope x pre).environment env tick)
  have native := NativePath.fromField (multiplyScope x pre) Executable.multiply schedule
  simp only [Nat.add_zero] at native
  have args := (multiplyStage x).arguments s
  have carried (e : InstructionObservation) (seenHere : e ∈ seen) := owned e seenHere
  have writes (e : InstructionObservation) (seenHere : e ∈ seen) (p : Word)
      (written : (observedAccessEvent e).writes p) : (stackRegion c.cpu).Contains p := by
    have localWrite := (carried e seenHere).2.1 p written
    change (fieldRegion (Crypto.Ed25519.FeMul.ARM64.resultAddr ((multiplyStage x).enter s))).Contains p ∨
      (Crypto.Ed25519.FeMul.ARM64.scratchRegion ((multiplyStage x).enter s)).Contains p at localWrite
    rw [mulResult x pre, mulScratch x pre] at localWrite
    have fits : freezeSourceOffset x + 32 ≤ 448 := by cases x <;> decide
    exact localWrite.elim (slice_inside c.stackValid fits (by decide) p)
      (slice_inside c.stackValid (by decide : 192 + 64 ≤ 448) (by decide) p)
  have pc : out.pc = base + BitVec.ofNat 64 ((multiplyStage x).site + 4) := by
    rw [value.returns, show (childMultiply x pre).cpu = (multiplyStage x).enter s from rfl,
      args.2.2.2.2.2.2.2.2, pre.pc, BitVec.add_assoc]
    cases x <;> rfl
  have post := advanceTail pre native args.2.2.2.2.2.2.1 value.live pc
    (value.abi.stack.trans args.2.2.2.2.1)
    (platformCompose (fieldEntryPlatform (multiplyStage x) s) (platformFromABI value.abi))
    ((value.abi.x18_to_x30 ⟨20, by decide⟩ (by decide)).trans args.2.2.2.1)
    ((value.abi.x18_to_x30 ⟨19, by decide⟩ (by decide)).trans args.2.2.1) writes
  refine ⟨out, seen, serial, native, bound, value, post, fun e hit => (multiplyScope x pre).access (owned e hit), ?_⟩
  intro p held excluded
  rw [← args.2.2.2.2.2.2.1]
  exact native.keepsCells _ (fun e hit p write => (owned e hit).2.1 p write) p held excluded

theorem freezeChildPath {base : Word} {c : Invocation base} {s : State} (x : Bool)
    (pre : FieldTail c s (freezeStage x)) (env : BorrowEnvironment (borrow base c.cpu) (fun _ => True))
    (tick : Nat) :
    ∃ out seen, Replay (Crypto.Ed25519.Freeze.ARM64.image (freezeRegion base).base)
      ((freezeStage x).enter s) Crypto.Ed25519.Freeze.ARM64.program seen
      (Crypto.Ed25519.Freeze.ARM64.Standard.run ((freezeStage x).enter s)) ∧
      NativePath base env tick ((freezeStage x).enter s) seen out ∧
      seen.length ≤ 31 ∧ Crypto.Ed25519.Freeze.ARM64.Standard.Result (childFreeze x pre) out ∧
      (Crypto.X25519.Add.ARM64.readWords out.mem
        (Crypto.Ed25519.Freeze.ARM64.Standard.resultAddr (childFreeze x pre).cpu)).bytes =
        Crypto.Ed25519.Freeze.rfcFreeze (Crypto.Ed25519.Freeze.ARM64.Standard.input (childFreeze x pre).cpu).bytes ∧
      EncoderTail c out ((freezeStage x).site + 4) ∧
      (∀ ev ∈ seen, CallAccess (borrow base c.cpu) (observedAccessEvent ev)) ∧
      ∀ p, (borrow base c.cpu).protected p →
        ¬(Crypto.Ed25519.Freeze.ARM64.Standard.freezeScope (freezeRegion base).base (childFreeze x pre).cpu).exclusive p →
        out.mem.cells p = s.mem.cells p := by
  obtain ⟨out, seen, serial, schedule, bound, value, exactBytes, owned⟩ :=
    runFreeze (childFreeze x pre) ((freezeScope x pre).environment env tick)
  have native := NativePath.fromField (freezeScope x pre) Executable.freeze schedule
  simp only [Nat.add_zero] at native
  have args := (freezeStage x).arguments s
  have writes (e : InstructionObservation) (seenHere : e ∈ seen) (p : Word)
      (written : (observedAccessEvent e).writes p) : (stackRegion c.cpu).Contains p := by
    have localWrite := (owned e seenHere).2.1 p written
    change (fieldRegion (Crypto.Ed25519.Freeze.ARM64.Standard.resultAddr ((freezeStage x).enter s))).Contains p at localWrite
    rw [freezeCallDestination x pre] at localWrite
    exact slice_inside c.stackValid (freezeDestinationFits x) (by decide) p localWrite
  have pc : out.pc = base + BitVec.ofNat 64 ((freezeStage x).site + 4) := by
    rw [value.returns, show (childFreeze x pre).cpu = (freezeStage x).enter s from rfl,
      args.2.2.2.2.2.2.2.2, pre.pc, BitVec.add_assoc]
    cases x <;> rfl
  have post := advanceTail pre native args.2.2.2.2.2.2.1 value.live pc
    (value.abi.stack.trans args.2.2.2.2.1)
    (platformCompose (fieldEntryPlatform (freezeStage x) s) (platformFromABI value.abi))
    ((value.abi.x18_to_x30 ⟨20, by decide⟩ (by decide)).trans args.2.2.2.1)
    ((value.abi.x18_to_x30 ⟨19, by decide⟩ (by decide)).trans args.2.2.1) writes
  refine ⟨out, seen, serial, native, bound, value, exactBytes, post, fun e hit => (freezeScope x pre).access (owned e hit), ?_⟩
  intro p held excluded
  rw [← args.2.2.2.2.2.2.1]
  exact native.keepsCells _ (fun e hit p write => (owned e hit).2.1 p write) p held excluded

end Crypto.Ed25519.PointEncode.ARM64
