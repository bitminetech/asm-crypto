import Proofs.BlsFp2Inverse.X86MulOperands

namespace Crypto.BlsFp2Inverse.X86_64

set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

open X86 Crypto.Baseline

variable {fast : Bool}
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.BlsFpInverse.X86_64.Standard (limbs_kept)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpMul.X86_64.StandardCall (afterSave pushed_byte scratchRegion stackRegion savedBase)
open Crypto.P256.ModPow.X86_64 (read_word_of_agreement)

theorem spill_within (s : Cpu) (p : Val) (inside : (scratchRegion s).Contains p) :
    (stackRegion s).Contains p := by
  change (savedBase s).toNat ≤ p.toNat ∧ p.toNat < (savedBase s).toNat + 56 at inside
  change (savedBase s).toNat ≤ p.toNat ∧ p.toNat < (savedBase s).toNat + 64
  exact ⟨inside.1, by have h := inside.2; omega⟩

private theorem read_of_cells {m n : Mem} {p : Val}
    (same : (byteView m).cells p = (byteView n).cells p) : m.read p = n.read p := by
  rw [← Crypto.X86_64.byteView_read m p, ← Crypto.X86_64.byteView_read n p]
  exact Crypto.ARM64.Imported.read8_of_cell p same

theorem adx_afterSave (s : Cpu) : Crypto.BlsFpMul.X86_64.ADX.afterSave s = afterSave s := rfl

attribute [local irreducible] afterSave

theorem spill_keeps (s : Cpu) (valid : (scratchRegion s).Valid) (r : Region)
    (apart : (scratchRegion s).Disjoint r) :
    ∀ p, r.Contains p → (afterSave s).mem.read p = s.mem.read p := by
  intro p cell
  have off := caller_outside_delta (scratchRegion s) valid p (fun hit => apart p ⟨hit, cell⟩)
  change 56 ≤ (p - savedBase s).toNat at off
  exact read_of_cells (m := (afterSave s).mem) (n := s.mem) (pushed_byte s p off)

def mulCode (fast : Bool) :=
  if fast then Crypto.BlsFpMul.X86_64.ADX.stagedCode else Crypto.BlsFpMul.X86_64.StandardCall.stagedCode

def mulObserve (fast : Bool) (s : Cpu) :=
  if fast then Crypto.BlsFpMul.X86_64.ADX.observe (mulCode true) s
  else Crypto.BlsFpMul.X86_64.StandardCall.observe (mulCode false) s

def MulInputs (fast : Bool) (s : Cpu) (base : Val) : Prop :=
  if fast then Crypto.BlsFpMul.X86_64.ADX.Inputs s base
  else Crypto.BlsFpMul.X86_64.StandardCall.Inputs s base

structure MultiplyResult (s out : Cpu) (answer : Crypto.BlsFpNeg.Words) : Prop where
  memory : byteView out.mem = Crypto.BlsFpNeg.ARM64.writeWords (byteView (afterSave s).mem) (s.regs.get .rdx) answer
  value : answer.value = Crypto.BlsFpMul.referenceValue (readLimbs (afterSave s).mem (s.regs.get .rdi)).value
    (readLimbs (afterSave s).mem (s.regs.get .rsi)).value
  returns : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  rbp : out.regs.get .rbp = s.regs.get .rbp
  rbx : out.regs.get .rbx = s.regs.get .rbx
  live : out.ms = none

set_option maxRecDepth 22000 in
set_option maxHeartbeats 450000 in
theorem multiply_run {base : Val} {c : Invocation fast base} {site : Site} {before entry : Cpu}
    (kind : site.operation = .multiply) (regs : ChildRegisters fast site base c.cpu before entry)
    (ctx : CallContext c entry) (input : MulInputs fast entry (codeBase fast base .multiply)) :
    let out := execute (mulCode fast) entry
    ∃ (events : List Event) (answer : Crypto.BlsFpNeg.Words),
      LinkedReplay (family fast base) c.authority entry events out ∧
      MultiplyResult entry out answer ∧ events = mulObserve fast entry := by
  have pointers := mul_pointers kind regs
  have result : Crypto.BlsFpMul.X86_64.StandardCall.resultRegion entry =
      site.destination.area (layout c.cpu) := by
    unfold Crypto.BlsFpMul.X86_64.StandardCall.resultRegion
    rw [pointers.result]
    cases site <;> rfl
  have apart : (stackRegion entry).Disjoint (Crypto.BlsFpMul.X86_64.StandardCall.resultRegion entry) := by
    rw [result]
    intro p hit
    exact nestedFrame_apart_slot c _ (tracked_destination site) p
      ⟨multiply_frame_inside pointers.stack p hit.1, hit.2⟩
  have valid : (Crypto.BlsFpMul.X86_64.StandardCall.resultRegion entry).Valid := by
    rw [result]
    exact slot_valid (valid_layout c) _ (tracked_destination site)
  have ret : canonical (entry.mem.readSize .q (entry.regs.get .rsp)) = true := by
    rw [regs.returnAddress]
    exact c.canonicalResume site
  have spill := multiply_frame_valid (c := c) pointers.stack
  have grants := multiply_grants c kind pointers
  cases fast with
  | false =>
    open Crypto.BlsFpMul.X86_64.StandardCall in
    exact by
      have input : Inputs entry (codeBase false base .multiply) := input
      change ∃ events answer, LinkedReplay (family false base) c.authority entry events
          (execute stagedCode entry) ∧ MultiplyResult entry (execute stagedCode entry) answer ∧
          events = observe stagedCode entry
      let words := accumWords (reducedState entry)
      have answer : NativeResult entry (execute stagedCode entry) words :=
        native_result entry (codeBase false base .multiply) input spill valid apart ret
      obtain ⟨events, child⟩ := fragment_replay (off := 0) image_checked (by simpa using input.entry)
        (ctx.loaded .multiply) (c.codeRights .multiply) (call_grants input grants) answer.live
      refine ⟨events, words, lift_multiply child, ?_, child.observes⟩
      refine ⟨?_, ?_, answer.returns, answer.stack, answer.rbp, answer.rbx, answer.live⟩
      · exact answer.memory
      · simpa only [pack_words] using answer.value
  | true =>
    open Crypto.BlsFpMul.X86_64.ADX in
    exact by
      have input : Inputs entry (codeBase true base .multiply) := input
      change ∃ events answer, LinkedReplay (family true base) c.authority entry events
          (execute stagedCode entry) ∧ MultiplyResult entry (execute stagedCode entry) answer ∧
          events = observe stagedCode entry
      let words := accumWords (reducedState entry)
      have answer : NativeResult entry (execute stagedCode entry) words :=
        native_result entry (codeBase true base .multiply) input spill valid apart ret
      obtain ⟨events, child⟩ := fragment_replay (off := 0) image_checked (by simpa using input.entry)
        (ctx.loaded .multiply) (c.codeRights .multiply) (call_grants input grants) answer.live
      refine ⟨events, words, lift_adx child, ?_, child.observes⟩
      refine ⟨?_, ?_, answer.returns, answer.stack, answer.rbp, answer.rbx, answer.live⟩
      · simpa only [adx_afterSave] using answer.memory
      · simpa only [pack_words, adx_afterSave] using answer.value

end Crypto.BlsFp2Inverse.X86_64
