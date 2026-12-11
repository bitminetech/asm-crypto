import Proofs.Ed25519PointMul.ARM64NeutralReplay

namespace Crypto.Ed25519.PointMul.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords writeWords_outside)
open Crypto.Ed25519.PointEncode (WellFormed)
open Crypto.Ed25519.PointAdd.ARM64 (pointAt)

theorem stackAtLoop {base : Word} {s : State} (c : Invocation base) (stack : s.sp = c.cpu.sp - 480#64) :
    ∀ p, (roundStack s).Contains p → (stackRegion c.cpu).Contains p := by
  intro p hp
  unfold roundStack Region.Contains at hp
  unfold stackRegion Region.Contains
  rw [stack, BitVec.sub_sub] at hp
  change (c.cpu.sp - 1216#64).toNat ≤ p.toNat ∧ p.toNat < (c.cpu.sp - 1216#64).toNat + 1120 at hp
  change (c.cpu.sp - 1216#64).toNat ≤ p.toNat ∧ p.toNat < (c.cpu.sp - 1216#64).toNat + 1216
  omega

theorem physicalSlot {base : Word} (c : Invocation base) (i : Fin 96) :
    (stackRegion c.cpu).Contains (c.cpu.sp - 96#64 + BitVec.ofNat 64 i.val) := by
  have atSlot : c.cpu.sp - 96#64 + BitVec.ofNat 64 i.val = (stackRegion c.cpu).base + BitVec.ofNat 64 (1120 + i.val) := by
    unfold stackRegion
    simp only [BitVec.ofNat_add, ← BitVec.add_assoc]
    bv_omega
  rw [atSlot]
  exact caller_region_contains_offset _ (stackFits c) _ (by change 1120 + i.val < 1216; have := i.isLt; omega)

theorem slotOutsideLoop {base : Word} {s : State} (c : Invocation base) (sp : s.sp = c.cpu.sp - 480#64) (i : Fin 96) :
    ¬(roundStack s).Contains (c.cpu.sp - 96#64 + BitVec.ofNat 64 i.val) := by
  have gap : c.cpu.sp - 96#64 + BitVec.ofNat 64 i.val =
      (roundStack s).base + BitVec.ofNat 64 (1120 + i.val) := by
    unfold roundStack
    rw [sp]
    simp only [BitVec.ofNat_add, ← BitVec.add_assoc]
    bv_omega
  have valid : (roundStack s).Valid := by
    have q : roundStack s = roundStack { c.cpu with sp := c.cpu.sp - 480#64 } := by unfold roundStack; rw [sp]
    rw [q]
    exact spaceFits c.workspace
  unfold Region.Contains
  rw [gap, BitVec.toNat_add, BitVec.toNat_ofNat]
  unfold Region.Valid at valid
  have width : (roundStack s).base.toNat + (1120 + i.val) < 2^64 := by
    have inStack := physicalSlot c i
    rw [gap] at inStack
    unfold stackRegion roundStack at *
    change (c.cpu.sp - 1216#64).toNat ≤ _ ∧ _ < (c.cpu.sp - 1216#64).toNat + 1216 at inStack
    have n : (1216#64 : Word) ≤ c.cpu.sp := c.stackFits
    have eq : s.sp - 736#64 = c.cpu.sp - 1216#64 := by rw [sp, BitVec.sub_sub]; rfl
    change (s.sp - 736#64).toNat + (1120 + i.val) < 2^64
    rw [eq, BitVec.toNat_sub_of_le n]
    have top := c.cpu.sp.isLt
    have small := i.isLt
    have low := c.stackFits
    change c.cpu.sp.toNat - 1216 + (1120 + i.val) < 2^64
    omega
  have offset : 1120 + i.val < 2^64 := by have := i.isLt; omega
  rw [Nat.mod_eq_of_lt offset, Nat.mod_eq_of_lt width]
  change ¬(_ ≤ _ ∧ _ < (roundStack s).base.toNat + 1120)
  omega

theorem neutralOutside {base : Word} (c : Invocation base) (p : Word)
    (outside : ¬(stackRegion c.cpu).Contains p) : (neutralMemory c.cpu 4).cells p = c.cpu.mem.cells p := by
  have near : 128 ≤ (p - (c.cpu.sp - 480#64)).toNat := by
    by_contra! h
    rw [← address_reconstruct (c.cpu.sp - 480#64) p, neutralAddress] at outside
    exact outside (caller_region_contains_offset _ (stackFits c) _ (by change 736 + _ < 1216; omega))
  unfold neutralMemory
  rw [writeWords_outside _ _ _ _ _ near]
  exact copyFrame c 4 (by decide) p outside

private theorem neutralKeepsBase {s t : State} (h : NeutralPrefix s t 4) :
    pointAt t (t.sp + 256#64) = pointAt s (inputPoint s).base := by
  let before := t.setMem (copyMemory s 4)
  have copied := copyValue (t := before) h.stack rfl
  change pointAt before (t.sp + 256#64) = _ at copied
  rw [← copied]
  apply keepPoint
  intro j
  rw [h.mem, h.stack]
  change (writeWords (copyMemory s 4) (s.sp - 480#64) _ 16).cells _ = (copyMemory s 4).cells _
  apply writeWords_outside
  rw [BitVec.add_assoc, ← show BitVec.ofNat 64 256 = 256#64 from rfl, ← BitVec.ofNat_add,
    address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := j.isLt; omega)]
  omega

theorem neutralKeepsSlots {s t : State} (h : NeutralPrefix s t 4) (i : Fin 96) :
    t.mem.cells (s.sp - 96#64 + BitVec.ofNat 64 i.val) =
      (frameMem s 96#64).cells (s.sp - 96#64 + BitVec.ofNat 64 i.val) := by
  let p := s.sp - 96#64 + BitVec.ofNat 64 i.val
  have outer : (p - (s.sp - 480#64)).toNat = 384 + i.val := by
    have atSlot : p = s.sp - 480#64 + BitVec.ofNat 64 (384 + i.val) := by
      unfold p
      simp only [BitVec.ofNat_add, ← BitVec.add_assoc]
      bv_omega
    rw [atSlot, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; omega)]
  have inner : (p - copyDst s).toNat = 128 + i.val := by
    have atSlot : p = copyDst s + BitVec.ofNat 64 (128 + i.val) := by
      unfold p copyDst
      simp only [BitVec.ofNat_add, ← BitVec.add_assoc]
      bv_omega
    rw [atSlot, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; omega)]
  change t.mem.cells p = (frameMem s 96#64).cells p
  rw [h.mem, neutralMemory, writeWords_outside _ _ _ _ _ (by omega), copyMemory]
  exact writeWords_outside _ _ _ _ _ (by omega)

structure LoopStart (base : Word) (s out : State) : Prop where
  pc : out.pc = base + 208#64
  live : out.status = .Running
  stack : out.sp = s.sp - 480#64
  result : out.readReg64 .x19 = s.readReg64 .x2
  scalar : out.readReg64 .x20 = s.readReg64 .x0
  index : out.readReg64 .x21 = 255#64
  point : pointAt out (out.sp + 256#64) = pointAt s (inputPoint s).base
  scalarBytes : scalarAt out (out.readReg64 .x20) = scalarAt s (inputScalar s).base
  workspace : RoundWorkspace base out
  input : ScalarInput out
  neutral : pointAt out out.sp = neutralBytes
  outside : ∀ p, ¬(stackRegion s).Contains p → out.mem.cells p = s.mem.cells p
  saved : ∀ i : Fin 96, let p := s.sp - 96#64 + BitVec.ofNat 64 i.val
    out.mem.cells p = (frameMem s 96#64).cells p

def startTrace (pc sp point : Word) : List InstructionObservation :=
  neutralTrace pc sp point 4 ++
    [⟨pc + 204#64, pc + 208#64, sp - 480#64, sp - 480#64, []⟩]

theorem startReplay {base : Word} (c : Invocation base) :
    ∃ out events, LinkedExecution (image base) c.cpu events out ∧ events.length = 52 ∧ LoopStart base c.cpu out ∧ events = startTrace c.cpu.pc c.cpu.sp (inputPoint c.cpu).base := by
  obtain ⟨t, prior, path, count, h, trace⟩ := neutralReplay c 4 (by decide)
  let out := runDecoded mulIndexCode t
  have sp : out.sp = t.sp := rfl
  have mem : out.mem = t.mem := rfl
  have index : out.readReg64 .x21 = 255#64 := by
    simp (config := {decide := true}) [out, mulIndexCode, runDecoded, execInstWithSvc, execMoveWide,
      State.readReg64, State.readReg, State.writeReg64, State.writeReg, State.advancePC, RegFile.read, RegFile.write]
  have result : out.readReg64 .x19 = c.cpu.readReg64 .x2 := h.result
  have scalar : out.readReg64 .x20 = c.cpu.readReg64 .x0 := h.scalar
  have live : out.status = .Running := h.live.trans c.running
  have tailPC : t.pc = base + 204#64 := h.pc.trans (by rw [c.entry])
  obtain ⟨e, tail, tailCount, tailTrace⟩ := localFragment_exact pointMul_decodes.2.2.2.2.1 tailPC
    (path.keeps_code c.wrapper) live
  have run := path.append tail
  have frame (p : Word) (hp : ¬(stackRegion c.cpu).Contains p) : out.mem.cells p = c.cpu.mem.cells p :=
    (congrArg (·.cells p) (mem.trans h.mem)).trans (neutralOutside c p hp)
  have outStack := sp.trans h.stack
  have scalarEq : scalarRegion out = inputScalar c.cpu := by unfold scalarRegion inputScalar; rw [scalar]
  have workspace := c.workspace.transportFrom run outStack rfl (fun p hp =>
    frame p (fun stack => c.coefficientStack p ⟨stack, hp⟩))
  refine ⟨out, prior ++ e, run, by rw [List.length_append, count, tailCount]; rfl,
    ⟨?_, live, outStack, result, scalar, index, ?_, ?_, workspace, ?_, ?_, frame, ?_⟩, ?_⟩
  · change t.pc + 4#64 = _
    rw [tailPC, BitVec.add_assoc]
    rfl
  · change pointAt out _ = _
    unfold pointAt
    rw [mem, sp]
    exact neutralKeepsBase h
  · rw [scalar]
    apply Vector.ext
    intro j hj
    simp only [scalarAt, Vector.getElem_ofFn]
    apply congrArg UInt8.ofBitVec
    apply read8_of_cell
    exact frame _ (fun inside => c.scalarSeparate _ ⟨inside, caller_region_contains_offset _ c.scalarFits j hj⟩)
  · rw [show ScalarInput out = _ from rfl]
    refine ⟨scalarEq.symm ▸ c.scalarFits, ?_, ?_⟩
    · rw [scalarEq]
      intro p ⟨stk, field⟩
      exact c.scalarSeparate p ⟨stackAtLoop c outStack p stk, field⟩
    · rw [scalarEq]
      exact fun p hp => keepsReadable run p 1 (c.scalarRead p hp)
  · unfold pointAt
    rw [mem, sp]
    exact neutralBinding h rfl
  · intro j
    rw [mem]
    exact neutralKeepsSlots h j

  · rw [startTrace, trace, tailTrace]
    have headPC : t.pc = c.cpu.pc + 204#64 := h.pc
    change _ ++ [InstructionObservation.mk t.pc (t.pc + 4#64) t.sp t.sp []] = _
    rw [headPC, h.stack, BitVec.add_assoc]
    rfl

end Crypto.Ed25519.PointMul.ARM64
