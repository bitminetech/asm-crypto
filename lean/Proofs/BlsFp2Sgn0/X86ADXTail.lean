import Proofs.BlsFp2Sgn0.X86ADXTailGrants

namespace Crypto.BlsFp2Sgn0.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset enteredFrame pushedMemory frame_saved_word returnCode
  restoredState restored_stack_and_link restored_live restored_register return_run store64_outside)
open Crypto.X86_64 (Event savedReg platformState)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFpCanonical.X86_64 (framed framed_memory)
open Crypto.BlsFp2SignBit.X86_64.StandardCall (transfer)

variable {base : Val} {c : Invocation base}

def savedArea (s : Cpu) := regionSlice (wideStack s) 232 48

private theorem saved_address (s : Cpu) : (savedArea s).base = savedBase s := by
  simp only [savedArea, wideStack, regionSlice, savedBase, stack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [show -(280#64) + 232#64 = -(48#64) by decide +kernel]

private theorem link_address (s : Cpu) : (linkRegion s).base = stack s := by
  simp only [linkRegion, regionSlice, wideStack, BitVec.sub_add_cancel]

private theorem call_address (s : Cpu) : (componentLink s).base = stack s - 112#64 := by
  simp only [componentLink, regionSlice, wideStack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [show -(280#64) + 168#64 = -(112#64) by decide +kernel]

private theorem saved_valid (c : Invocation base) : (savedArea c.cpu).Valid :=
  regionSlice_valid _ _ _ c.stackValid (by decide : 232 + 48 ≤ 288)

private theorem saved_exterior {upper : Bool} {s : Cpu} (g : ChildPoint c upper s) (p : Val)
    (saved : (savedArea c.cpu).Contains p) : ¬(childScope base s).exclusive p := by
  intro used
  rcases used with stack | output
  · rw [g.owned] at stack
    exact regionSlices_disjoint _ _ _ _ _ c.stackValid (by decide : 0 + 168 ≤ 232)
      (by decide : 232 + 48 ≤ 288) p ⟨stack, saved⟩
  · rw [g.output_region] at output
    exact regionSlices_disjoint _ _ _ _ _ c.stackValid (by decide : 176 + 48 ≤ 232)
      (by decide : 232 + 48 ≤ 288) p ⟨output, saved⟩

private theorem saved_call (c : Invocation base) (p : Val)
    (saved : (savedArea c.cpu).Contains p) : 8 ≤ (p - (stack c.cpu - 112#64)).toNat := by
  rw [← call_address]
  apply caller_outside_delta (componentLink c.cpu)
    (regionSlice_valid _ _ _ c.stackValid (by decide : 168 + 8 ≤ 288)) p
  intro inside
  exact regionSlices_disjoint _ _ _ _ _ c.stackValid (by decide : 168 + 8 ≤ 232)
    (by decide : 232 + 48 ≤ 288) p ⟨inside, saved⟩

private theorem saved_outside_output (c : Invocation base) (p : Val) (saved : (savedArea c.cpu).Contains p) :
    ¬(outputRegion c.cpu).Contains p := fun output =>
  c.stackOutput p ⟨regionSlice_inside _ _ _ c.stackValid (by decide : 232 + 48 ≤ 288) p saved, output⟩

private theorem first_call_saved (c : Invocation base) (p : Val) (saved : (savedArea c.cpu).Contains p) :
    (calledFirst c).mem.read p = (framed c.cpu).mem.read p := by
  have pre := first_facts c.cpu
  have address : (entered c.cpu).regs.get .rsp - 8#64 = stack c.cpu - 112#64 := by
    rw [pre.stack, BitVec.sub_sub]
    rfl
  change ((entered c.cpu).mem.writeSize .q ((entered c.cpu).regs.get .rsp - 8#64) (firstLink base)).read p = _
  rw [address, store64_outside _ _ _ _ (saved_call c p saved)]
  rfl

private theorem second_call_saved {s : Cpu} (f : AfterFirst c s) (p : Val) (saved : (savedArea c.cpu).Contains p) :
    (calledSecond c s).mem.read p = s.mem.read p := by
  change ((prepared s).mem.writeSize .q ((prepared s).regs.get .rsp - 8#64) (secondLink base)).read p = _
  rw [(prepare_effect s f.live).memory]
  have addr : (prepared s).regs.get .rsp - 8#64 = stack c.cpu - 112#64 := by
    change stack (prepared s) - 8#64 = _
    rw [second_stack f, BitVec.sub_sub]
    rfl
  rw [addr, store64_outside _ _ _ _ (saved_call c p saved)]

set_option maxRecDepth 16000 in
theorem saved_value {s t : Cpu} {g : ChildPoint c false (calledFirst c)} {h : ChildPoint c true (calledSecond c s)}
    (f : AfterFirst c s) (a : ComponentResult g s) (b : ComponentResult h t)
    (select : EmitResult c t (emitted t)) (i : Fin 6) :
    (emitted t).mem.readSize .q (savedBase c.cpu + BitVec.ofNat 64 (savedOffset i)) = c.cpu.regs.get (savedReg i) := by
  have frame : (emitted t).mem.readSize .q (savedBase c.cpu + BitVec.ofNat 64 (savedOffset i)) =
      (framed c.cpu).mem.readSize .q (savedBase c.cpu + BitVec.ofNat 64 (savedOffset i)) := by
    apply Mem.readN_congr _ _ _ 8
    intro j width
    let p := savedBase c.cpu + BitVec.ofNat 64 (savedOffset i) + BitVec.ofNat 64 j
    have held : (savedArea c.cpu).Contains p := by
      dsimp only [p]
      rw [← saved_address, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply caller_region_contains_offset _ (saved_valid c)
      have limit := i.isLt
      change 8 * (5 - i.val) + j < 48
      omega
    exact (select.exterior p (saved_outside_output c p held)).trans
      ((b.frame p (saved_exterior h p held)).trans ((second_call_saved f p held).trans
        ((a.frame p (saved_exterior g p held)).trans (first_call_saved c p held))))
  have value := frame_saved_word .key c.cpu i
  rw [Crypto.HMACSHA256.X86_64.frame_saved_memory] at value
  rw [framed_memory] at frame
  exact frame.trans value

private theorem link_stable (c : Invocation base) : StableRegion c (linkRegion c.cpu) := by
  intro p atLink writable
  rcases c.permissions.write p writable with owned | dest
  · exact regionSlices_disjoint _ _ _ _ _ c.stackValid (by decide : 0 + 280 ≤ 280)
      (by decide : 280 + 8 ≤ 288) p ⟨owned, atLink⟩
  · exact c.stackOutput p ⟨regionSlice_inside _ _ _ c.stackValid (by decide : 280 + 8 ≤ 288) p atLink, dest⟩

set_option maxRecDepth 15000 in
set_option maxHeartbeats 6500000 in
private theorem link_keep {s : Cpu} {seen : List Event} (run : LinkedReplay (family base) c.authority c.cpu seen s) :
    s.mem.readSize .q (stack c.cpu) = c.cpu.mem.readSize .q (stack c.cpu) := by
  apply Mem.readN_congr _ _ _ 8
  intro i fits
  apply run.keeps_unwritable
  apply link_stable c
  rw [← link_address]
  exact caller_region_contains_offset _ (regionSlice_valid _ _ _ c.stackValid (by decide : 280 + 8 ≤ 288)) _ fits

def finished (s : Cpu) := restoredState (emitted s) 56 4

structure TailResult (c : Invocation base) (s : Cpu) : Prop where
  word : s.mem.readSize .q (outputRegion c.cpu).base =
    reference (readLimbs c.cpu.mem (coefficient c.cpu false).base).bytes
      (readLimbs c.cpu.mem (coefficient c.cpu true).base).bytes
  statusCode : s.regs.get .rax = 0#64
  link : s.rip = c.cpu.mem.readSize .q (stack c.cpu)
  sp : stack s = stack c.cpu + 8#64
  saved : ∀ i : Fin 6, s.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  live : s.ms = none

set_option maxRecDepth 16000 in
theorem tail_native {t : Cpu} {seen : List Event}
    (before : LinkedReplay (family base) c.authority c.cpu seen t)
    (select : EmitResult c t (emitted t))
    (grant : ∀ e ∈ observations emit t, ∀ a ∈ e.2.2, ∀ p, Crypto.X86_64.DataByte a p →
      canonical p = true ∧ (if a.write then c.authority.writable p else c.authority.readable p))
    (started : t.ms = none)
    (status : t.regs.get .rax = 0#64)
    (ip : t.rip = secondLink base)
    (saved : ∀ i : Fin 6, (emitted t).mem.readSize .q (savedBase c.cpu + BitVec.ofNat 64 (savedOffset i)) =
      c.cpu.regs.get (savedReg i)) :
    ∃ events, LinkedReplay (family base) c.authority t events (finished t) ∧ TailResult c (finished t) ∧
      events = observations emit t ++ observations (returnCode 56 4) (emitted t) := by
  have code := c.code_authority .wrapper
  have loaded := before.keeps_code code (c.images .wrapper)
  have result : LinkedReplay (family base) c.authority t (observations emit t) (emitted t) :=
    fragment_replay select_checked (by simpa [secondLink] using ip) loaded code grant select.live
  have restoredSP : (emitted t).regs.get .rsp + 56#64 = savedBase c.cpu := by
    rw [show (emitted t).regs.get .rsp = _ from select.sp, scratch_address,
      savedBase, stack, BitVec.sub_eq_add_neg, BitVec.add_assoc,
      show -(104#64) + 56#64 = -(48#64) by decide +kernel]
    exact (BitVec.sub_eq_add_neg _ _).symm
  have returnSlot : (emitted t).regs.get .rsp + 56#64 + 48#64 = stack c.cpu := by
    rw [restoredSP]
    exact BitVec.sub_add_cancel _ _
  have target : canonical ((emitted t).mem.readSize .q ((emitted t).regs.get .rsp + 56#64 + 48#64)) = true := by
    rw [returnSlot, link_keep (before.append result)]
    exact c.returnCanonical
  have finish : execute (returnCode 56 4) (emitted t) = finished t :=
    return_run _ _ _ select.live target
  have live : (finished t).ms = none := (restored_live _ _ _).trans select.live
  have leave := fragment_replay end_checked select.ip (result.keeps_code code loaded) code
    (fun _ spot _ access p byte => restore_grants select.live select.sp spot access p byte) (finish.symm ▸ live)
  rw [finish] at leave
  have ret := restored_stack_and_link (emitted t) 56 4
  refine ⟨_, result.append leave, ⟨?_, ?_, ?_, ?_, ?_, live⟩, rfl⟩
  · exact (congrArg (fun m : Mem => m.readSize .q (outputRegion c.cpu).base) ret.2.2).trans select.word
  · have keeps : (finished t).regs.get .rax = (emitted t).regs.get .rax := by
      simp (config := {decide := true}) [finished, restoredState, Crypto.HMACSHA256.X86_64.readyReturn,
        Crypto.HMACSHA256.X86_64.returnSlots, Crypto.HMACSHA256.X86_64.restoreSlot,
        Crypto.HMACSHA256.X86_64.releaseFrame, Regs.get_set_ne]
    exact keeps.trans ((emit_effect t started).statusRegister.trans status)
  · exact ret.2.1.trans ((congrArg ((emitted t).mem.readSize .q) returnSlot).trans (link_keep (before.append result)))
  · have adjust : (emitted t).regs.get .rsp + 56#64 + 56#64 = stack c.cpu + 8#64 := by
      rw [← returnSlot, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
      rfl
    exact ret.1.trans adjust
  · intro i
    have word := restored_register (emitted t) 56 4 i
    change (finished t).regs.get (savedReg i) =
      (emitted t).mem.readSize .q ((emitted t).regs.get .rsp + 56#64 + BitVec.ofNat 64 (savedOffset i)) at word
    rw [restoredSP] at word
    exact word.trans (saved i)

end Crypto.BlsFp2Sgn0.X86_64.ADX
