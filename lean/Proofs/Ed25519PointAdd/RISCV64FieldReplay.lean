import Proofs.Ed25519PointAdd.RISCV64FieldFrame
import Proofs.Ed25519PointEncode.RISCV64SerialChildren
import Proofs.Ed25519PointEncode.RISCV64FieldValue
import Proofs.Ed25519PublicKey.RISCV64PublicSegments

namespace Crypto.Ed25519.PointAdd.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.RISCV64
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.ARM64.Imported (address_reconstruct allPerm_true_iff)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace CallerText observePolyCode observePoly_eq)

open Crypto.Ed25519.PointEncode.RISCV64 (idleSchedule regionRAM)
open Crypto.X25519.Add.RISCV64 (memoryWords)
open Crypto.X25519.Add (fieldRegion)
open Crypto.Ed25519.PointEncode.RISCV64 (heldField)

private def idleEvent : AccessEvent := ⟨fun _ => False, fun _ => False, fun _ => False, fun _ => False⟩

private theorem idleAllowed (scope : BorrowScope) : EnvironmentAccess scope idleEvent :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

private theorem idleState {P : Addr → Prop} (tick : Nat) (s : CPU) :
    s.write ((idleSchedule P).advance tick s) = s := by cases s; rfl

private theorem serial {image : List (Array UInt8)} {base : Addr} {P : Addr → Prop} {tick : Nat}
    {s out : CPU} {ops : List Op} {events : List (List Access)}
    (ran : ScheduledExecution image base (idleSchedule P) tick s ops events out) :
    Replay image base s ops events out := by
  induction ran with
  | nil => exact .nil _
  | step fetched grants tail ih =>
    rw [idleState] at fetched grants ih ⊢
    exact .step fetched grants ih

theorem rootRAM {base : Addr} (c : Invocation base) (p : Addr)
    (h : (borrow base c.cpu).protected p) : RAMWindow p 1 := by
  rcases h with ((code | ⟨op, child⟩ | input | right | coefficient) | (stack | output))
  · exact regionRAM _ c.text.ram p code
  · cases op <;> exact regionRAM _ (c.child _).ram p child
  · exact regionRAM _ c.inputRAM p input
  · exact regionRAM _ c.rightRAM p right
  · exact regionRAM _ c.coefficientRAM p coefficient
  · exact regionRAM _ c.stack.ram p stack
  · exact regionRAM _ c.outputRAM p output

theorem liftPoly {image : List (Array UInt8)} {base : Addr} {root : Addr} (c : Invocation root)
    {s out : CPU} {ops : List Op} {events : List (List Access)}
    (path : Replay image base s ops events out)
    (text : CallerText image base (byteLength image + 2) s)
    (rights : ScopedPermissions (borrow root c.cpu) s.mem)
    (even : base.toNat % 2 = 0) (packed : ∀ b ∈ image, ChunkPacked b)
    (valid : (image.all fun b => (decodeChunk b).any validPoly) = true)
    (decode : ∀ m n, DecodeProfile m → n < image.length → ChunkImageDecodeAt polyInstruction decodeChunk image m n) :
    BorrowedSailTrace (borrow root c.cpu).protected s events out := by
  have code : CodeGrants image base s :=
    ⟨even, (allPerm_true_iff ..).mpr (fun i fit => (allPerm_true_iff ..).mp text.exec i (by omega))⟩
  have place : ChunkCodePlacement image base s.mem := ⟨text.ram, text.exec, packed⟩
  have held (j : Nat) (fit : j < byteLength image + 2) :=
    rights.exec _ ((allPerm_true_iff ..).mp text.exec j fit)
  have owned := path.borrowed_accesses rights
  exact BorrowedSailTrace.fromPolyReplay path text.loaded code place held rights
    (fun e seen a present data => data_window_of_scope (owned e seen a present) (rootRAM c) data) valid decode

def values (base : Addr) (s : CPU) : Values := fun slot => (memoryWords s (SlotAddress base s slot)).bytes

private theorem calledValues (base : Addr) (s : CPU) (i : Cursor) : values base (called i s) = values base s := by
  have r := calledRegisters s i
  funext slot
  cases slot <;> simp only [values, SlotAddress, memoryWords, r.memory, r.stack, r.resultBase]

private theorem wordsWithMemory {s t : CPU} (same : s.mem = t.mem) (p : Addr) :
    memoryWords s p = memoryWords t p := by
  simp only [memoryWords, same]

private theorem sharedAddWords (s : CPU) (p : Addr) :
    Crypto.Ed25519.Add.RISCV64.memoryWords s p = memoryWords s p := by
  unfold Crypto.Ed25519.Add.RISCV64.memoryWords memoryWords
  rfl

def childProgram : Operation → List Op
  | .multiply => Crypto.Ed25519.FeMul.RISCV64.program
  | .add => Crypto.Ed25519.Add.RISCV64.program
  | .sub => Crypto.Ed25519.Sub.RISCV64.program

structure ChildTrace {base : Addr} (c : Invocation base) (s out : CPU) (i : Cursor) where
  events : List (List Access)
  path : BorrowedSailTrace (borrow base c.cpu).protected (called i s) events out
  bound : events.length ≤ (match (stage i).operation with | .multiply => 236 | .add => 54 | .sub => 55)
  pc : out.pc = base + BitVec.ofNat 64 (stageEnd i)
  status : out.reg 10#5 = 0
  stack : out.reg 2#5 = s.reg 2#5
  resultBase : out.reg 8#5 = s.reg 8#5
  platform : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → out.reg r = (called i s).reg r
  observations : events = observePolyCode (childProgram (stage i).operation) (called i s)
  outside : ∀ p, ¬(fieldRegion (SlotAddress base s (stage i).dst)).Contains p →
    ¬(⟨s.reg 2#5 - 64#64, 64⟩ : Region).Contains p → out.mem.cells p = s.mem.cells p
  field : (stage i).Relation (values base s (stage i).left) (values base s (stage i).right) (values base out (stage i).dst)

private theorem fieldAddress {base : Addr} {c : Invocation base} {s out : CPU} {i : Cursor}
    (trace : ChildTrace c s out i) (slot : Slot) : SlotAddress base out slot = SlotAddress base s slot := by
  cases slot
  · exact congrArg (· + _) trace.stack
  · exact congrArg (· + _) trace.resultBase
  · rfl

theorem ChildTrace.keepsValue {base : Addr} {c : Invocation base} {s out : CPU} {i : Cursor}
    (trace : ChildTrace c s out i) (h : StageBoundary c s i) (slot : Slot) (valid : slot.Valid)
    (distinct : slot ≠ (stage i).dst) : values base out slot = values base s slot := by
  unfold values
  rw [fieldAddress trace slot]
  have ram := (h.slotExtent valid).1
  refine heldField (region := fieldRegion (SlotAddress base s slot)) ram.noWrap rfl ?_
  intro p inside
  exact trace.outside p
    (fun dst => h.slotDisjoint (stage_slots i).2.2.1 valid (Ne.symm distinct) p ⟨dst, inside⟩)
    (fun scratch => h.scratchDisjoint valid p ⟨scratch, inside⟩)

set_option maxRecDepth 12000
set_option maxHeartbeats 400000

attribute [local irreducible] execute called memoryWords

private theorem addDecode (m : Machine) (i : Nat) (profile : DecodeProfile m)
    (inside : i < Crypto.Ed25519.Add.RISCV64.instructions.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk Crypto.Ed25519.Add.RISCV64.instructions m i := by
  apply ed25519addDecodeAtStarts m profile i
  rw [← Option.some.inj ed25519addDecodeStartsComplete]
  exact List.mem_range.mpr inside

private theorem subDecode (m : Machine) (i : Nat) (profile : DecodeProfile m)
    (inside : i < Crypto.Ed25519.Sub.RISCV64.instructions.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions m i := by
  open Crypto.Ed25519.Sub.RISCV64 in
  have all : edSubStarts0 ++ edSubStarts1 ++ edSubStarts2 ++ edSubStarts3 = List.range Crypto.Ed25519.Sub.RISCV64.instructions.length := by
    decide +kernel
  have selected : i ∈ edSubStarts0 ++ edSubStarts1 ++ edSubStarts2 ++ edSubStarts3 := by
    rw [all]
    exact List.mem_range.mpr inside
  rcases List.mem_append.mp selected with first | last
  · rcases List.mem_append.mp first with first | third
    · rcases List.mem_append.mp first with a | b
      · exact edSubDecodePart0 m profile _ a
      · exact edSubDecodePart1 m profile _ b
    · exact edSubDecodePart2 m profile _ third
  · exact edSubDecodePart3 m profile _ last

theorem serialMul {base : Addr} {c : Invocation base} {s : CPU} {i : Cursor}
    (h : StageBoundary c s i) (op : (stage i).operation = .multiply) :
    ∃ out, Nonempty (ChildTrace c s out i) := by
  let child := multiplyCall h op
  let env : child.Environment := ⟨idleSchedule _, fun _ _ => idleEvent, fun _ _ => idleAllowed _⟩
  obtain ⟨out, events, _, ran, bound, result, owned⟩ :=
    Crypto.Ed25519.FeMul.RISCV64.Standard.scheduledMul child env

  have txt := h.childText .multiply
  have r := calledRegisters s i
  have perms : ScopedPermissions (borrow base c.cpu) (called i s).mem := r.memory.symm ▸ h.permissions
  have even : (childBase base .multiply).toNat % 2 = 0 := by
    have := h.childAlignment .multiply
    omega
  have native : Replay Crypto.Ed25519.FeMul.RISCV64.instructions (childBase base .multiply)
      (called i s) Crypto.Ed25519.FeMul.RISCV64.program events out := serial ran
  have placed : CallerText Crypto.Ed25519.FeMul.RISCV64.instructions (childBase base .multiply)
      (byteLength Crypto.Ed25519.FeMul.RISCV64.instructions + 2) (called i s) := txt
  have lifted := liftPoly c native placed perms even (by unfold ChunkPacked; decide +kernel)
    Crypto.Ed25519.FeMul.RISCV64.sail_valid Crypto.Ed25519.FeMul.RISCV64.sail_decode
  refine ⟨out, ⟨⟨events, lifted, by rw [op]; exact bound, result.returnPc.trans h.link, result.status,
    (result.saved 2#5 (by decide +kernel)).trans r.stack,
    (result.saved 8#5 (by decide +kernel)).trans r.resultBase, ?_, ?_, ?_, ?_⟩⟩⟩
  · rintro k (rfl | rfl) <;> exact result.saved _ (by decide +kernel)
  · rw [op, observePoly_eq]
    exact native.observations_eq
  · intro p noResult noScratch
    have scratchGeom : Crypto.Ed25519.FeMul.RISCV64.scratchRegion child.cpu =
        (⟨s.reg 2#5 - 64#64, 64⟩ : Region) := by
      change (⟨(called i s).reg 2#5 - 64#64, 64⟩ : Region) = _
      rw [r.stack]
    have noResultChild : ¬(fieldRegion ((called i s).reg 12#5)).Contains p := h.arguments.2.2.symm ▸ noResult
    exact (multiplyFrame child native p noResultChild (scratchGeom.symm ▸ noScratch)).trans
      (congrArg (·.cells p) r.memory)
  · unfold Stage.Relation
    rw [op]
    change Crypto.X25519.Mul.RepresentsProduct
      (memoryWords s (SlotAddress base s (stage i).left)).bytes
      (memoryWords s (SlotAddress base s (stage i).right)).bytes
      (memoryWords out (SlotAddress base out (stage i).dst)).bytes
    have f := result.rfcResidue
    change EthLib.Base.ByteOrder.ofLE (memoryWords out ((called i s).reg 12#5)).bytes % Crypto.Ed25519.FeMul.rfcPrime =
      Crypto.Ed25519.FeMul.rfcProduct (memoryWords (called i s) ((called i s).reg 10#5)).bytes
        (memoryWords (called i s) ((called i s).reg 11#5)).bytes at f
    rw [h.arguments.2.2, h.arguments.1, h.arguments.2.1, wordsWithMemory r.memory, wordsWithMemory r.memory] at f
    have address : SlotAddress base out (stage i).dst = SlotAddress base s (stage i).dst := by
      rcases shape : (stage i).dst with off | off
      · exact congrArg (· + BitVec.ofNat 64 off) ((result.saved 2#5 (by decide +kernel)).trans r.stack)
      · exact congrArg (· + BitVec.ofNat 64 off) ((result.saved 8#5 (by decide +kernel)).trans r.resultBase)
      · rfl
    rw [address]
    exact f

theorem serialAdd {base : Addr} {c : Invocation base} {s : CPU} {i : Cursor}
    (h : StageBoundary c s i) (op : (stage i).operation = .add) :
    ∃ out, Nonempty (ChildTrace c s out i) := by
  let child := addCall h op
  let env : child.Environment := ⟨idleSchedule _, fun _ _ => idleEvent, fun _ _ => idleAllowed _⟩
  obtain ⟨out, a, b, d, _, ran, bound, result, owned⟩ :=
    Crypto.Ed25519.Add.RISCV64.Standard.scheduledAdd child env
  let events := a ++ b ++ d
  have txt := h.childText .add
  have r := calledRegisters s i
  have perms : ScopedPermissions (borrow base c.cpu) (called i s).mem := r.memory.symm ▸ h.permissions
  have even : (childBase base .add).toNat % 2 = 0 := by
    have := h.childAlignment .add
    omega
  have native : Replay Crypto.Ed25519.Add.RISCV64.instructions (childBase base .add)
      (called i s) Crypto.Ed25519.Add.RISCV64.program events out := serial ran
  have placed : CallerText Crypto.Ed25519.Add.RISCV64.instructions (childBase base .add)
      (byteLength Crypto.Ed25519.Add.RISCV64.instructions + 2) (called i s) := txt
  have lifted := liftPoly c native placed perms even (by unfold ChunkPacked; decide +kernel)
    (by decide +kernel) addDecode
  refine ⟨out, ⟨⟨events, lifted, by rw [op]; exact bound, result.returnPc.trans h.link, result.status,
    (result.saved 2#5 (by decide +kernel)).trans r.stack,
    (result.saved 8#5 (by decide +kernel)).trans r.resultBase, ?_, ?_, ?_, ?_⟩⟩⟩
  · rintro k (rfl | rfl) <;> exact result.saved _ (by decide +kernel)
  · rw [op, observePoly_eq]
    exact native.observations_eq
  · intro p noResult _
    have noResultChild : ¬(fieldRegion ((called i s).reg 12#5)).Contains p := h.arguments.2.2.symm ▸ noResult
    exact (addFrame child native p noResultChild).trans (congrArg (·.cells p) r.memory)
  · unfold Stage.Relation
    rw [op]
    change Crypto.X25519.Add.RepresentsSum
      (memoryWords s (SlotAddress base s (stage i).left)).bytes
      (memoryWords s (SlotAddress base s (stage i).right)).bytes
      (memoryWords out (SlotAddress base out (stage i).dst)).bytes
    have f := result.fieldValue
    change EthLib.Base.ByteOrder.ofLE (Crypto.Ed25519.Add.RISCV64.memoryWords out ((called i s).reg 12#5)).bytes % Crypto.Ed25519.Add.rfcPrime =
      Crypto.Ed25519.Add.rfcSum (Crypto.Ed25519.Add.RISCV64.memoryWords (called i s) ((called i s).reg 10#5)).bytes
        (Crypto.Ed25519.Add.RISCV64.memoryWords (called i s) ((called i s).reg 11#5)).bytes at f
    rw [sharedAddWords, sharedAddWords, sharedAddWords, h.arguments.2.2, h.arguments.1, h.arguments.2.1, wordsWithMemory r.memory, wordsWithMemory r.memory] at f
    have address : SlotAddress base out (stage i).dst = SlotAddress base s (stage i).dst := by
      rcases shape : (stage i).dst with off | off
      · exact congrArg (· + BitVec.ofNat 64 off) ((result.saved 2#5 (by decide +kernel)).trans r.stack)
      · exact congrArg (· + BitVec.ofNat 64 off) ((result.saved 8#5 (by decide +kernel)).trans r.resultBase)
      · rfl
    rw [address]
    exact f

theorem serialSub {base : Addr} {c : Invocation base} {s : CPU} {i : Cursor}
    (h : StageBoundary c s i) (op : (stage i).operation = .sub) :
    ∃ out, Nonempty (ChildTrace c s out i) := by
  let child := subCall h op
  let env : child.Environment := ⟨idleSchedule _, fun _ _ => idleEvent, fun _ _ => idleAllowed _⟩
  obtain ⟨out, a, b, d, _, ran, bound, result, owned⟩ :=
    Crypto.Ed25519.Sub.RISCV64.Standard.scheduledSub child env
  let events := a ++ b ++ d
  have txt := h.childText .sub
  have r := calledRegisters s i
  have perms : ScopedPermissions (borrow base c.cpu) (called i s).mem := r.memory.symm ▸ h.permissions
  have even : (childBase base .sub).toNat % 2 = 0 := by
    have := h.childAlignment .sub
    omega
  have native : Replay Crypto.Ed25519.Sub.RISCV64.instructions (childBase base .sub)
      (called i s) Crypto.Ed25519.Sub.RISCV64.program events out := serial ran
  have placed : CallerText Crypto.Ed25519.Sub.RISCV64.instructions (childBase base .sub)
      (byteLength Crypto.Ed25519.Sub.RISCV64.instructions + 2) (called i s) := txt
  have lifted := liftPoly c native placed perms even (by unfold ChunkPacked; decide +kernel)
    (by decide +kernel) subDecode
  refine ⟨out, ⟨⟨events, lifted, by rw [op]; exact bound, result.returnPc.trans h.link, result.status,
    (result.saved 2#5 (by decide +kernel)).trans r.stack,
    (result.saved 8#5 (by decide +kernel)).trans r.resultBase, ?_, ?_, ?_, ?_⟩⟩⟩
  · rintro k (rfl | rfl) <;> exact result.saved _ (by decide +kernel)
  · rw [op, observePoly_eq]
    exact native.observations_eq
  · intro p noResult _
    have noResultChild : ¬(fieldRegion ((called i s).reg 12#5)).Contains p := h.arguments.2.2.symm ▸ noResult
    exact (subFrame child native p noResultChild).trans (congrArg (·.cells p) r.memory)
  · unfold Stage.Relation
    rw [op]
    change Crypto.Reference.Curve25519Sub.RepresentsDifference
      (memoryWords s (SlotAddress base s (stage i).left)).bytes
      (memoryWords s (SlotAddress base s (stage i).right)).bytes
      (memoryWords out (SlotAddress base out (stage i).dst)).bytes
    have f := result.fieldValue
    change EthLib.Base.ByteOrder.ofLE (memoryWords out ((called i s).reg 12#5)).bytes % Crypto.Ed25519.Sub.rfcPrime =
      Crypto.Ed25519.Sub.rfcDifference (memoryWords (called i s) ((called i s).reg 10#5)).bytes
        (memoryWords (called i s) ((called i s).reg 11#5)).bytes at f
    rw [h.arguments.2.2, h.arguments.1, h.arguments.2.1, wordsWithMemory r.memory, wordsWithMemory r.memory] at f
    have address : SlotAddress base out (stage i).dst = SlotAddress base s (stage i).dst := by
      rcases shape : (stage i).dst with off | off
      · exact congrArg (· + BitVec.ofNat 64 off) ((result.saved 2#5 (by decide +kernel)).trans r.stack)
      · exact congrArg (· + BitVec.ofNat 64 off) ((result.saved 8#5 (by decide +kernel)).trans r.resultBase)
      · rfl
    rw [address]
    exact f

end Crypto.Ed25519.PointAdd.RISCV64
