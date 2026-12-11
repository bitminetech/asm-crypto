import Proofs.Ed25519PointAdd.ARM64FieldCalls
import Proofs.Ed25519PointDouble.ARM64Replay
import Proofs.Ed25519PointEncode.ARM64FieldValue

namespace Crypto.Ed25519.PointAdd.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (Replay checkStraightLine_permitted)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.BlsFp2SignBit.ARM64.StandardCall (stationary)
open Crypto.Ed25519.PointDouble.ARM64 (stationaryReplay keepsRead keepsCell mapRun)
open Crypto.X25519.Add (fieldRegion)
open Crypto.X25519.Add.ARM64 (readWords)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Ed25519.PointEncode.ARM64 (heldField)

set_option maxRecDepth 14000
set_option maxHeartbeats 1500000

def image (base : Word) : Option Operation → Program
  | none => program base
  | some op => childImage base op

def childOps : Operation → List Instr
  | .multiply => Crypto.Ed25519.FeMul.ARM64.program
  | .add => Crypto.Ed25519.Add.ARM64.program
  | .sub => Crypto.Ed25519.Sub.ARM64.program

def values (base : Word) (s : State) : Values := fun slot => (readWords s.mem (slotAddress base s slot)).bytes

def childBound : Operation → Nat
  | .multiply => 152
  | .add | .sub => 21

structure ChildTrace {base : Word} (c : Invocation base) (s out : State) (i : Cursor) where
  events : List InstructionObservation
  replay : Replay (childImage base (stage i).operation) (childEntry i s) (childOps (stage i).operation) events out
  path : LinkedExecution (image base) (childEntry i s) events out
  bound : events.length ≤ childBound (stage i).operation
  status : out.readReg64 .x0 = 0
  live : out.status = .Running
  pc : out.pc = base + BitVec.ofNat 64 (callStart i + 16)
  abi : ModeledCPUABI (childEntry i s) out
  stack : out.sp = s.sp
  destination : out.readReg64 .x19 = s.readReg64 .x19
  outside : ∀ p, ¬(fieldRegion (slotAddress base s (stage i).dst)).Contains p →
    ¬(⟨s.sp - 64#64, 64⟩ : Region).Contains p → out.mem.cells p = s.mem.cells p
  field : (stage i).Relation (values base s (stage i).left) (values base s (stage i).right) (values base out (stage i).dst)

theorem ChildTrace.keepsValue {base : Word} {c : Invocation base} {s out : State} {i : Cursor}
    (trace : ChildTrace c s out i) (h : StageBoundary c s i) (slot : Slot) (valid : slot.Valid)
    (distinct : slot ≠ (stage i).dst) : values base out slot = values base s slot := by
  have address : slotAddress base out slot = slotAddress base s slot := by
    cases slot
    · exact congrArg (· + _) trace.stack
    · exact congrArg (· + _) trace.destination
    · rfl
  unfold values
  rw [address]
  apply heldField (region := fieldRegion (slotAddress base s slot)) (h.slotExtent valid) rfl
  intro p here
  exact trace.outside p
    (fun dst => h.slotDisjoint (stage_slots i).2.2.1 valid (Ne.symm distinct) p ⟨dst, here⟩)
    (fun stk => h.scratchDisjoint valid p ⟨stk, here⟩)

theorem serialMul {base : Word} {c : Invocation base} {s : State} {i : Cursor}
    (h : StageBoundary c s i) (op : (stage i).operation = .multiply) :
    ∃ out, Nonempty (ChildTrace c s out i) := by
  let child := multiplyCall h op
  obtain ⟨out, events, native, schedule, count, result, owned⟩ :=
    Crypto.Ed25519.FeMul.ARM64.Standard.scheduledMul child (stationary (Crypto.Ed25519.FeMul.ARM64.mulScope _ child.cpu))
  have ident := stationaryReplay native schedule rfl
  have native' : Replay (Crypto.Ed25519.FeMul.ARM64.image (childBase base .multiply))
      (childEntry i s) Crypto.Ed25519.FeMul.ARM64.program events out := ident.symm ▸ native
  have localOps := checkStraightLine_permitted Crypto.Ed25519.FeMul.ARM64.image_decodes
  have linked := replay_linked (imageAt := image base) (routine := some .multiply) native' localOps
  have r := arguments i s
  have stack := result.abi.stack.trans r.stack
  have dst := (result.abi.x18_to_x30 ⟨19, by decide⟩ (by decide)).trans r.frame
  refine ⟨out, ⟨⟨events, ?_, linked, ?_, result.status, result.live, result.returns.trans h.link,
    result.abi, stack, dst, ?_, ?_⟩⟩⟩
  · rw [op]
    exact native'
  · rw [op]
    exact count
  · intro p noResult noScratch
    have frame := keepsCell linked owned p
    apply (frame ?_).trans (congrArg (·.cells p) r.memory)
    intro exclusive

    rcases exclusive with output | scratch
    · apply noResult
      change (fieldRegion ((childEntry i s).readReg64 .x2)).Contains p at output
      rwa [h.dstArgument] at output
    · apply noScratch
      change (⟨(childEntry i s).sp - 64#64, 64⟩ : Region).Contains p at scratch
      rwa [r.stack] at scratch

  · unfold Stage.Relation
    rw [op]
    change Crypto.X25519.Mul.RepresentsProduct
      (readWords s.mem (slotAddress base s (stage i).left)).bytes
      (readWords s.mem (slotAddress base s (stage i).right)).bytes
      (readWords out.mem (slotAddress base out (stage i).dst)).bytes
    have f := result.rfcResidue
    change EthLib.Base.ByteOrder.ofLE (readWords out.mem ((childEntry i s).readReg64 .x2)).bytes %
      Crypto.Ed25519.FeMul.rfcPrime =
      Crypto.Ed25519.FeMul.rfcProduct
        (readWords (childEntry i s).mem ((childEntry i s).readReg64 .x0)).bytes
        (readWords (childEntry i s).mem ((childEntry i s).readReg64 .x1)).bytes at f
    rw [h.dstArgument, h.leftArgument, h.rightArgument, r.memory] at f
    have address : slotAddress base out (stage i).dst = slotAddress base s (stage i).dst := by
      cases shape : (stage i).dst <;> first | exact congrArg (· + _) stack | exact congrArg (· + _) dst | rfl
    rw [address]
    exact f

theorem serialAdd {base : Word} {c : Invocation base} {s : State} {i : Cursor}
    (h : StageBoundary c s i) (op : (stage i).operation = .add) :
    ∃ out, Nonempty (ChildTrace c s out i) := by
  let child := addCall h op
  obtain ⟨out, events, native, schedule, count, result, owned⟩ :=
    Crypto.Ed25519.Add.ARM64.Standard.scheduledAdd child (stationary (Crypto.Ed25519.Add.ARM64.Standard.addScope _ child.cpu))
  have ident := stationaryReplay native schedule rfl
  have native' : Replay (Crypto.Ed25519.Add.ARM64.image (childBase base .add))
      (childEntry i s) Crypto.Ed25519.Add.ARM64.program events out := ident.symm ▸ native
  have localOps := checkStraightLine_permitted Crypto.Ed25519.Add.ARM64.image_decodes
  have linked := replay_linked (imageAt := image base) (routine := some .add) native' localOps
  have r := arguments i s
  have stack := result.abi.stack.trans r.stack
  have dst := (result.abi.x18_to_x30 ⟨19, by decide⟩ (by decide)).trans r.frame
  refine ⟨out, ⟨⟨events, ?_, linked, ?_, result.status, result.live, result.returns.trans h.link,
    result.abi, stack, dst, ?_, ?_⟩⟩⟩
  · rw [op]
    exact native'
  · rw [op]
    exact count
  · intro p noResult noScratch
    have frame := keepsCell linked owned p
    apply (frame ?_).trans (congrArg (·.cells p) r.memory)
    intro exclusive

    apply noResult
    change (fieldRegion ((childEntry i s).readReg64 .x2)).Contains p at exclusive
    rwa [h.dstArgument] at exclusive

  · unfold Stage.Relation
    rw [op]
    change Crypto.X25519.Add.RepresentsSum
      (readWords s.mem (slotAddress base s (stage i).left)).bytes
      (readWords s.mem (slotAddress base s (stage i).right)).bytes
      (readWords out.mem (slotAddress base out (stage i).dst)).bytes
    have f := result.fieldValue
    change EthLib.Base.ByteOrder.ofLE (readWords out.mem ((childEntry i s).readReg64 .x2)).bytes %
      Crypto.Ed25519.Add.rfcPrime =
      Crypto.Ed25519.Add.rfcSum
        (readWords (childEntry i s).mem ((childEntry i s).readReg64 .x0)).bytes
        (readWords (childEntry i s).mem ((childEntry i s).readReg64 .x1)).bytes at f
    rw [h.dstArgument, h.leftArgument, h.rightArgument, r.memory] at f
    have address : slotAddress base out (stage i).dst = slotAddress base s (stage i).dst := by
      cases shape : (stage i).dst <;> first | exact congrArg (· + _) stack | exact congrArg (· + _) dst | rfl
    rw [address]
    exact f

theorem serialSub {base : Word} {c : Invocation base} {s : State} {i : Cursor}
    (h : StageBoundary c s i) (op : (stage i).operation = .sub) :
    ∃ out, Nonempty (ChildTrace c s out i) := by
  let child := subCall h op
  obtain ⟨out, events, native, schedule, count, result, owned⟩ :=
    Crypto.Ed25519.Sub.ARM64.Standard.scheduledSub child (stationary (Crypto.Ed25519.Sub.ARM64.Standard.subScope _ child.cpu))
  have ident := stationaryReplay native schedule rfl
  have native' : Replay (Crypto.Ed25519.Sub.ARM64.image (childBase base .sub))
      (childEntry i s) Crypto.Ed25519.Sub.ARM64.program events out := ident.symm ▸ native
  have localOps := checkStraightLine_permitted Crypto.Ed25519.Sub.ARM64.image_decodes
  have linked := replay_linked (imageAt := image base) (routine := some .sub) native' localOps
  have r := arguments i s
  have stack := result.abi.stack.trans r.stack
  have dst := (result.abi.x18_to_x30 ⟨19, by decide⟩ (by decide)).trans r.frame
  refine ⟨out, ⟨⟨events, ?_, linked, ?_, result.status, result.live, result.returns.trans h.link,
    result.abi, stack, dst, ?_, ?_⟩⟩⟩
  · rw [op]
    exact native'
  · rw [op]
    exact count
  · intro p noResult noScratch
    have frame := keepsCell linked owned p
    apply (frame ?_).trans (congrArg (·.cells p) r.memory)
    intro exclusive

    apply noResult
    change (fieldRegion ((childEntry i s).readReg64 .x2)).Contains p at exclusive
    rwa [h.dstArgument] at exclusive

  · unfold Stage.Relation
    rw [op]
    change Crypto.Reference.Curve25519Sub.RepresentsDifference
      (readWords s.mem (slotAddress base s (stage i).left)).bytes
      (readWords s.mem (slotAddress base s (stage i).right)).bytes
      (readWords out.mem (slotAddress base out (stage i).dst)).bytes
    have f := result.fieldValue
    change EthLib.Base.ByteOrder.ofLE (readWords out.mem ((childEntry i s).readReg64 .x2)).bytes %
      Crypto.Ed25519.Sub.rfcPrime =
      Crypto.Ed25519.Sub.rfcDifference
        (readWords (childEntry i s).mem ((childEntry i s).readReg64 .x0)).bytes
        (readWords (childEntry i s).mem ((childEntry i s).readReg64 .x1)).bytes at f
    rw [h.dstArgument, h.leftArgument, h.rightArgument, r.memory] at f
    have address : slotAddress base out (stage i).dst = slotAddress base s (stage i).dst := by
      cases shape : (stage i).dst <;> first | exact congrArg (· + _) stack | exact congrArg (· + _) dst | rfl
    rw [address]
    exact f

end Crypto.Ed25519.PointAdd.ARM64
