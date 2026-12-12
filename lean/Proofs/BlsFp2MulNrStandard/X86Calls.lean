import Proofs.BlsFp2MulNrStandard.X86Stages

namespace Crypto.BlsFp2MulNrStandard.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.P256.ModAdd.X86_64 (loaded Replay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (saveRegister)
open Crypto.BlsFpSub.X86_64.Standard (entryResultAddr entryInputAddr entryRightAddr stackAddr)

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

structure Positioned {sha : Bool} {base : Val} (c : Call sha base) (hi : Bool) (s : Cpu) : Prop where
  pc : s.rip = base + BitVec.ofNat 64 (callOffset hi)
  sp : s.regs.get .rsp = c.cpu.regs.get .rsp - 24#64
  live : s.ms = none
  left : s.regs.get .rdi = (lane (left c.cpu) false).base
  right : s.regs.get .rsi = (lane (X86_64.left c.cpu) true).base
  result : s.regs.get .rdx = (lane (dst c.cpu) hi).base

theorem entered_position {sha : Bool} {base : Val} (c : Call sha base) :
    Positioned c false (entered c.cpu) := by
  refine ⟨by rw [entry_pc, c.pc], enter_stack _, (entry_live _).trans c.live, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [entered, spills, saveRegister, remembered, lane, offset,
      Crypto.HMACSHA256.regionSlice, left, right, dst, Regs.get_set_ne]

theorem ready_from_path {sha : Bool} {base : Val} (c : Call sha base) {hi : Bool} {s : Cpu}
    {before : List Crypto.X86_64.Event} (path : LinkedReplay (family sha base) (clipped c) c.cpu before s)
    (placed : Positioned c hi s) :
    LinkedReplay (family sha base) (clipped c) s [callEvent sha hi s] (invoked sha base hi s) ∧
      Ready c hi (invoked sha base hi s) := by
  have wrapper := path.keeps_code (loaded_authority c .wrapper) c.wrapperLoaded
  have branch := call_segment hi placed.pc wrapper placed.live (child_target c hi)
    (branch_grants c hi s placed.pc placed.sp)
  have complete := path.append branch
  have linked : stackAddr (invoked sha base hi s) = (frame c.cpu).base := by
    change (invoked sha base hi s).regs.get .rsp = _
    simp [invoked, Regs.get_set_same, placed.sp, frame, BitVec.sub_sub]
  have code : loaded (imageBytes sha (if hi then .add else .sub)) (childBase sha base hi)
      (invoked sha base hi s) := by
    cases hi
    · exact complete.keeps_code (loaded_authority c .sub) (c.scalarLoaded false)
    · exact complete.keeps_code (loaded_authority c .add) (c.scalarLoaded true)
  refine ⟨branch, ⟨rfl, code, placed.live,
    linked, branch_link _ _ _ _, resume_target c hi, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact (branch_preserves_reg _ _ _ _ .rdi (by decide)).trans placed.left
  · exact (branch_preserves_reg _ _ _ _ .rsi (by decide)).trans placed.right
  · exact (branch_preserves_reg _ _ _ _ .rdx (by decide)).trans placed.result
  · apply words_same _ _ _ rfl (lane_valid rfl c.leftExtent false)
    intro p hit
    have point := lane_member rfl c.leftExtent hit
    exact complete.keeps_unwritable p (fun grant => grant.2.elim
      (fun frameHit => c.stackLeft p ⟨frameHit, point⟩) (fun outHit => c.outputLeft p ⟨outHit, point⟩))
  · apply words_same _ _ _ rfl (lane_valid rfl c.leftExtent true)
    intro p hit
    have point := lane_member rfl c.leftExtent hit
    exact complete.keeps_unwritable p (fun grant => grant.2.elim
      (fun frameHit => c.stackLeft p ⟨frameHit, point⟩) (fun outHit => c.outputLeft p ⟨outHit, point⟩))
  · rw [words_same _ _ _ (by cases hi <;> rfl) (c.poolExtent hi) (fun p point =>
      complete.keeps_unwritable p (fun grant => grant.2.elim
        (fun frameHit => c.stackPool hi p ⟨frameHit, point⟩) (fun outHit => c.outputPool hi p ⟨outHit, point⟩)))]
    exact c.modulusMatches hi

open Crypto.BlsFpSub.X86_64.Standard in
theorem low_result {sha : Bool} {base : Val} (c : Call sha base) {s : Cpu}
    (ready : Ready c false s) :
    ∃ trace, Crypto.BlsFpSub.X86_64.Standard.Replay x86Instructions (childBase sha base false) (childAuthority c false s) s fullCode trace
        (Crypto.BlsFpSub.X86_64.Standard.run s) ∧
      LinkedReplay (family sha base) (childAuthority c false s) s trace (Crypto.BlsFpSub.X86_64.Standard.run s) ∧
      Result (sub_call ready) (Crypto.BlsFpSub.X86_64.Standard.run s) := by
  obtain ⟨trace, replay, linked, result, _⟩ := scalar_segment (sub_call ready)
  exact ⟨trace, replay, linked, result⟩

open Crypto.BlsFpAdd.X86_64.Standard in
theorem high_result {sha : Bool} {base : Val} (c : Call sha base) {s : Cpu}
    (ready : Ready c true s) :
    ∃ trace, Replay x86Instructions (childBase sha base true) (childAuthority c true s) s fullCode trace
        (Crypto.BlsFpAdd.X86_64.Standard.run s) ∧
      LinkedReplay (family sha base) (childAuthority c true s) s trace (Crypto.BlsFpAdd.X86_64.Standard.run s) ∧
      Result (add_call ready) (Crypto.BlsFpAdd.X86_64.Standard.run s) := by
  obtain ⟨trace, replay, linked, result, _⟩ := addition_segment (add_call ready)
  exact ⟨trace, replay, linked, result⟩

end Crypto.BlsFp2MulNrStandard.X86_64
