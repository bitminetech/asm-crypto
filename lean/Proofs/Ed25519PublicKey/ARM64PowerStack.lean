import Proofs.Ed25519PublicKey.ARM64PowerResult
import Proofs.Ed25519PublicKey.ARM64SnapshotSequence

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (enter_caller leave_caller run_append)
open Crypto.Reference.SHA512Block (Word)

private theorem loadOffset_stack (s : Arm64.State) (r₁ r₂ : BitVec 5)
    (base : Arm64.Reg) (off : Word) :
    (runDecoded [.ldp .W64 false (.gpr r₁) (.gpr r₂) (.Offset base off)] s).sp = s.sp := by
  simp only [runDecoded, Arm64.execInstWithSvc, Arm64.execLdp, Arm64.evalAddrMode]
  repeat' split
  all_goals rfl

private theorem storeOffset_stack (s : Arm64.State) (r₁ r₂ base : Arm64.Reg) (off : Word) :
    (runDecoded [.stp .W64 r₁ r₂ (.Offset base off)] s).sp = s.sp := by
  simp only [runDecoded, Arm64.execInstWithSvc, Arm64.execStp, Arm64.evalAddrMode]
  repeat' split
  all_goals rfl

private def KeepsStack (code : List Arm64.Instr) : Prop :=
  ∀ s : Arm64.State, (runDecoded code s).sp = s.sp

private theorem KeepsStack.append {first next : List Arm64.Instr}
    (a : KeepsStack first) (b : KeepsStack next) : KeepsStack (first ++ next) := by
  intro s
  rw [run_append, b, a]

private theorem powerSetup_stack (s : Arm64.State) : (runDecoded powerSetup s).sp = s.sp := by
  let beginCode : List Arm64.Instr := [.logicalShift .W64 .ORR .x19 .xzr .x2 .LSL 0,
    .logicalShift .W64 .ORR .x21 .xzr .x1 .LSL 0]
  let load1 : Arm64.Instr := .ldp .W64 false .x9 .x10 (.Offset .x0 0)
  let load2 : Arm64.Instr := .ldp .W64 false .x11 .x12 (.Offset .x0 16)
  let store1 : Arm64.Instr := .stp .W64 .x9 .x10 (.Offset .sp 0)
  let store2 : Arm64.Instr := .stp .W64 .x11 .x12 (.Offset .sp 16)
  let one : Arm64.Instr := .moveWide .W64 .MOVZ .x9 1#16 0
  let store3 : Arm64.Instr := .stp .W64 .x9 .xzr (.Offset .sp 32)
  let store4 : Arm64.Instr := .stp .W64 .xzr .xzr (.Offset .sp 48)
  let count : Arm64.Instr := .moveWide .W64 .MOVZ .x20 254#16 0
  have code : powerSetup = beginCode ++ [load1] ++ [load2] ++ [store1] ++ [store2] ++ [one] ++
      [store3] ++ [store4] ++ [count] := rfl
  have init : KeepsStack beginCode := fun _ => rfl
  have l1 : KeepsStack [load1] := fun t => loadOffset_stack t 9 10 .x0 0
  have l2 : KeepsStack [load2] := fun t => loadOffset_stack t 11 12 .x0 16
  have s1 : KeepsStack [store1] := fun t => storeOffset_stack t .x9 .x10 .sp 0
  have s2 : KeepsStack [store2] := fun t => storeOffset_stack t .x11 .x12 .sp 16
  have s3 : KeepsStack [store3] := fun t => storeOffset_stack t .x9 .xzr .sp 32
  have s4 : KeepsStack [store4] := fun t => storeOffset_stack t .xzr .xzr .sp 48
  have unit : KeepsStack [one] := fun _ => rfl
  have index : KeepsStack [count] := fun _ => rfl
  have all : KeepsStack (beginCode ++ [load1] ++ [load2] ++ [store1] ++ [store2] ++ [one] ++
      [store3] ++ [store4] ++ [count]) := (((((((init.append l1).append l2).append s1).append s2).append unit).append s3).append s4).append index
  exact (code.symm ▸ all) s

theorem powerEntered_stack (s : Arm64.State) (frame : SnapshotFrameGrant s) :
    (powerEntered s).sp = s.sp - 96#64 - 64#64 := by
  rw [powerEntered, powerSetup_stack, powerSaved, powerSave,
    enter_caller s 64#12 frame.aligned frame.frameAligned frame.write]
  rfl

private theorem linkedBranch_stack (s : Arm64.State) (disp : Word) :
    (linkedBranch s disp).sp = s.sp := rfl

private theorem squareEntry_stack (s : Arm64.State) : (squareEntry s).sp = s.sp := by
  have args : (runDecoded powerSquareArgs s).sp = s.sp := rfl
  exact (linkedBranch_stack _ _).trans args

private theorem productEntry_stack (s : Arm64.State) : (productEntry s).sp = (powerChosen (squared s)).sp := by
  have args (t : Arm64.State) : (runDecoded powerProductArgs t).sp = t.sp := rfl
  exact (linkedBranch_stack _ _).trans (args _)

private theorem probeLoad_stack (s : Arm64.State) : (powerLoaded s).sp = s.sp := by
  let index : Arm64.Instr := .bitfield .W64 .UBFM .x10 .x20 6 63
  let load : Arm64.Instr := .ldr .W64 .X64 false .x9 (.RegOffset .x21 .x10 .UXTX 3)
  have shape : powerLoaded s = runDecoded [load] (runDecoded [index] s) := rfl
  have keepIndex : (runDecoded [index] s).sp = s.sp := rfl
  have keepLoad (t : Arm64.State) : (runDecoded [load] t).sp = t.sp := by
    simp only [load, runDecoded, Arm64.execInstWithSvc, Arm64.execLdr, Arm64.evalAddrMode]
    repeat' split
    all_goals rfl
  exact (congrArg Arm64.State.sp shape).trans ((keepLoad _).trans keepIndex)

set_option maxRecDepth 8192 in
theorem chosen_stack (s : Arm64.State) : (powerChosen s).sp = s.sp := by
  have loaded := probeLoad_stack s
  have shifted : (powerShifted s).sp = (powerLoaded s).sp := by
    rw [powerShifted, Crypto.X25519.Invert.ARM64.shift_effect]
    rfl
  have chosen : (powerChosen s).sp = (powerShifted s).sp := by
    rw [powerChosen, Crypto.X25519.Invert.ARM64.skip_effect]
    split <;> rfl
  exact chosen.trans (shifted.trans loaded)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem powerRound_stack {base s index} (ready : PowerRoundPlacement base s index) :
    (powerRound base s).sp = s.sp := by
  have squaredSP : (squared s).sp = s.sp :=
    (field_result .mul (squareEntry s) ready.square).stack.trans (squareEntry_stack s)
  have chosenSP := (chosen_stack (squared s)).trans squaredSP
  have selectedSP : (powerRoundSelected base s).sp = s.sp := by
    unfold powerRoundSelected
    split
    · next yes =>
      exact (field_result .mul (productEntry s) (ready.product yes).field).stack.trans
        ((productEntry_stack s).trans chosenSP)
    · exact chosenSP
  unfold powerRound
  exact (latch_frame (powerRoundSelected base s)).2.trans selectedSP

attribute [local irreducible] powerPrefix powerEntered powerFinished powerCopied powerReturned

set_option maxRecDepth 8192 in
theorem powerPrefix_stack {base s} (place : PowerPlacement base s)
    (n : Nat) (fits : n ≤ 255) : (powerPrefix base s n).sp = (powerEntered s).sp := by
  induction n with
  | zero => rw [powerPrefix]
  | succ n ih =>
    rw [powerPrefix]
    exact (powerRound_stack (place.rounds ⟨n, by omega⟩)).trans (ih (by omega))

theorem powerOutput_stack (s : Arm64.State) : (runDecoded powerOutput s).sp = s.sp := by
  let a : Arm64.Instr := .ldp .W64 false .x9 .x10 (.Offset .sp 32)
  let b : Arm64.Instr := .ldp .W64 false .x11 .x12 (.Offset .sp 48)
  let c : Arm64.Instr := .stp .W64 .x9 .x10 (.Offset .x19 0)
  let d : Arm64.Instr := .stp .W64 .x11 .x12 (.Offset .x19 16)
  have code : powerOutput = [a] ++ [b] ++ [c] ++ [d] := rfl
  have left : KeepsStack [a] := fun t => loadOffset_stack t 9 10 .sp 32
  have right : KeepsStack [b] := fun t => loadOffset_stack t 11 12 .sp 48
  have store1 : KeepsStack [c] := fun t => storeOffset_stack t .x9 .x10 .x19 0
  have store2 : KeepsStack [d] := fun t => storeOffset_stack t .x11 .x12 .x19 16
  have all : KeepsStack ([a] ++ [b] ++ [c] ++ [d]) := ((left.append right).append store1).append store2
  exact (code.symm ▸ all) s

private theorem powerRestore_stack (s : Arm64.State)
    (aligned : ((s.sp + 64#64) &&& 15#64 == 0#64) = true)
    (reads : ∀ i : Fin 12, s.mem.canRead (s.sp + 64#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    (runDecoded powerRestore s).sp = s.sp + 64#64 + 96#64 := by
  unfold powerRestore
  rw [leave_caller _ 64#12 aligned reads]
  rfl

private theorem powerFinal_eq (base : Word) (s : Arm64.State) :
    powerFinished base s = powerPrefix base s 255 := by unfold powerFinished; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem powerReturned_stack {base s} (place : PowerPlacement base s) (input : PowerReturnMath base s)
    (frame : SnapshotFrameGrant s) : (powerReturned base s).sp = s.sp := by
  have final : (powerFinished base s).sp = s.sp - 96#64 - 64#64 :=
    (congrArg Arm64.State.sp (powerFinal_eq base s)).trans
      ((powerPrefix_stack place 255 (by decide)).trans (powerEntered_stack s frame))
  have copied : (powerCopied base s).sp = s.sp - 96#64 - 64#64 := by
    unfold powerCopied
    exact (powerOutput_stack _).trans final
  have restored : (powerReturned base s).sp = (powerCopied base s).sp + 64#64 + 96#64 := by
    unfold powerReturned
    exact powerRestore_stack (powerStatusReady (powerCopied base s)) input.aligned input.readable
  rw [restored, copied, BitVec.sub_add_cancel, BitVec.sub_add_cancel]

end Crypto.Ed25519.PublicKey.ARM64
