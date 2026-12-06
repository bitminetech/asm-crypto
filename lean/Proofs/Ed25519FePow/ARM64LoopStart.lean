import Proofs.Ed25519FePow.ARM64Bindings
import Proofs.Ed25519PublicKey.ARM64LinkedGrants

namespace Crypto.Ed25519.FePow.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.AES128CTR.ARM64 (nativeSaved)
open Crypto.Ed25519.PublicKey.ARM64
  (FieldAccess LinkedPath fieldOperations fieldProgram field_replays field_result
    linkedBranch_effect linkedBranch_replays linkedInstruction)
open Crypto.Poly1305.ARM64 (localInstruction)
open Crypto.X25519.Mul.ARM64 (StackRead StackWrite scratch)

structure FieldSlots (s : Arm64.State) : Prop where
  aligned : s.spAligned = true
  baseRead : ∀ i : Fin 4, s.mem.canRead (s.sp + BitVec.ofNat 64 (i.val * 8)) 8 = true
  accRead : ∀ i : Fin 4, s.mem.canRead (s.sp + 32#64 + BitVec.ofNat 64 (i.val * 8)) 8 = true
  accWrite : ∀ i : Fin 4, s.mem.canWrite (s.sp + 32#64 + BitVec.ofNat 64 (i.val * 8)) 8 = true
  scratchRead : StackRead s.mem (scratch s)
  scratchWrite : StackWrite s.mem (scratch s)

theorem FieldSlots.transport {s t : Arm64.State} (slots : FieldSlots s) (path : LinkedPath s t)
    (stack : t.sp = s.sp) : FieldSlots t := by
  obtain ⟨_, ran⟩ := path
  have temp : scratch t = scratch s := by unfold scratch; rw [stack]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Arm64.State.spAligned
    rw [stack]
    exact slots.aligned
  · intro i
    rw [stack]
    exact ran.keepsReadable _ _ (slots.baseRead i)
  · intro i
    rw [stack]
    exact ran.keepsReadable _ _ (slots.accRead i)
  · intro i
    rw [stack]
    exact ran.keepsWritable _ _ (slots.accWrite i)
  · intro i
    rw [temp]
    exact ran.keepsReadable _ _ (slots.scratchRead i)
  · intro i
    rw [temp]
    exact ran.keepsWritable _ _ (slots.scratchWrite i)

theorem field_access {s : Arm64.State} (slots : FieldSlots s) (square : Bool)
    (output : s.readReg64 .x0 = s.sp + 32#64) (left : s.readReg64 .x1 = s.sp + 32#64)
    (right : s.readReg64 .x2 = if square then s.sp + 32#64 else s.sp) : FieldAccess .mul s := by
  refine ⟨⟨?_, ?_, ?_⟩, fun _ => ⟨slots.aligned, slots.scratchRead, slots.scratchWrite⟩⟩
  · intro i
    rw [left]
    exact slots.accRead i
  · intro i
    rw [right]
    cases square
    · exact slots.baseRead i
    · exact slots.accRead i
  · intro i
    rw [output]
    exact slots.accWrite i

theorem PowerPath.linked {base s t} (path : PowerPath base s t) : LinkedPath s t := by
  obtain ⟨code, _, native, localForms⟩ := path
  apply LinkedPath.from native
  apply List.all_eq_true.mpr
  intro op member
  simp [linkedInstruction, (List.all_eq_true.mp localForms) op member]

structure LoopStart (base : Word) (s : Arm64.State) : Prop where
  pc : s.pc = base + 72#64
  live : s.status = .Running
  wrapper : (powerProgram base).CodeLoaded s.mem
  multiplier : (fieldProgram .mul (base + BitVec.ofNat 64 multiplierOffset)).CodeLoaded s.mem
  slots : FieldSlots s

structure SquareRun (base : Word) (s : Arm64.State) : Prop where
  site : (squareSite s).pc = base + 84#64
  siteLive : (squareSite s).status = .Running
  access : FieldAccess .mul (squareEntry s)
  text : (fieldProgram .mul (base + BitVec.ofNat 64 multiplierOffset)).CodeLoaded (squareEntry s).mem
  result : (squared s).pc = base + 88#64
  live : (squared s).status = .Running
  stack : (squared s).sp = s.sp
  keeps : ∀ i : Fin 3, let r := BitVec.ofNat 5 (19 + i.val)
    (squared s).readReg64 (.gpr r) = s.readReg64 (.gpr r)
  path : LinkedPath s (squared s)

private theorem square_site_control (s : Arm64.State) :
    (squareSite s).pc = s.pc + 12#64 ∧ (squareSite s).status = s.status := by
  refine ⟨?_, rfl⟩
  change s.pc + 4#64 + 4#64 + 4#64 = s.pc + 12#64
  simp only [BitVec.add_assoc]
  rfl

private theorem square_keeps (s : Arm64.State) (i : Fin 3) :
    let r := .gpr (BitVec.ofNat 5 (19 + i.val))
    (squareEntry s).readReg64 r = s.readReg64 r := by
  have small : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide +kernel
  rcases small i with rfl | rfl | rfl <;> rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem run_square {base s} (start : LoopStart base s) : SquareRun base s := by
  have control := square_site_control s
  have site : (squareSite s).pc = base + 84#64 := by
    rw [control.1, start.pc, BitVec.add_assoc]
    rfl
  have live := control.2.trans start.live
  have prelude := PowerPath.fragment power_decodes.2.2.1 start.pc start.wrapper live
  let disp := BitVec.ofNat 64 multiplierOffset - 84#64
  have call := linkedBranch_replays instructions base (squareSite s) 84 disp
    (by decide) power_decodes.2.2.2.1 site (prelude.keepCode start.wrapper) live
  have entry := linkedBranch_effect (squareSite s) disp
  have args : let t := squareEntry s
      t.readReg64 .x0 = s.sp + 32#64 ∧ t.readReg64 .x1 = s.sp + 32#64 ∧
        t.readReg64 .x2 = s.sp + 32#64 ∧ t.sp = s.sp ∧ t.mem = s.mem := by
    unfold squareEntry
    exact call_arguments s 32#12 disp
  have toward : LinkedPath s (squareEntry s) :=
    prelude.linked.trans (LinkedPath.from call (by decide +kernel))
  have stack := args.2.2.2.1
  have access := field_access (start.slots.transport toward stack) true
    (args.1.trans (congrArg (· + 32#64) stack.symm))
    (args.2.1.trans (congrArg (· + 32#64) stack.symm))
    (args.2.2.1.trans (congrArg (· + 32#64) stack.symm))
  have text : (fieldProgram .mul (base + BitVec.ofNat 64 multiplierOffset)).CodeLoaded (squareEntry s).mem :=
    args.2.2.2.2.symm ▸ start.multiplier
  have target : (squareEntry s).pc = base + BitVec.ofNat 64 multiplierOffset := by
    rw [show (squareEntry s).pc = _ from entry.target, site, BitVec.add_assoc]
    rfl
  have mulLive := entry.status.trans live
  obtain ⟨_, mul⟩ := field_replays .mul _ (squareEntry s) access target mulLive text
  have result := field_result .mul _ access
  have ret : (squared s).pc = base + 88#64 := by
    rw [show (squared s).pc = _ from result.returned.trans entry.link, site, BitVec.add_assoc]
    rfl
  refine ⟨site, live, access, text, ret, result.status.trans mulLive, result.stack.trans stack, ?_,
    toward.trans (LinkedPath.from mul (by decide +kernel))⟩
  intro i
  have saved : ∀ i : Fin 3, nativeSaved (BitVec.ofNat 5 (19 + i.val)).toNat = true := by decide +kernel
  exact (result.keeps.regs _ (saved i)).trans (square_keeps s i)

end Crypto.Ed25519.FePow.ARM64
