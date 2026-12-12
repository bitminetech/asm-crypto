import Proofs.BlsFp6AddStandard.X86Result

namespace Crypto.BlsFp6AddStandard.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event savedReg platformState)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFp2AddStandard.X86_64
  (entered returned slotOffset slotReg entry_slot tail_slot tail_other entered_other saved_not_sp
    tail_status tail_return tail_memory)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint)

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

attribute [local irreducible] Stage.out

theorem Run.final_words {sha : Bool} {base : Val} {c : Call sha base} (r : Run c)
    (i : Fin 3) :
    r.high.out.mem.readSize .q
      (r.high.out.regs.get .rsp + BitVec.ofNat 64 (slotOffset i - 8)) = c.cpu.regs.get (slotReg i) := by
  have shift : r.high.out.regs.get .rsp + BitVec.ofNat 64 (slotOffset i - 8) =
      (Crypto.BlsFp2AddStandard.X86_64.frame c.cpu).base + BitVec.ofNat 64 (slotOffset i) := by
    rw [(r.high.position r.highReady).2.1]
    fin_cases i <;> simp [slotOffset, Crypto.BlsFp2AddStandard.X86_64.frame] <;> bv_omega
  rw [shift, ← entry_slot]
  apply Mem.readN_congr _ _ _ 8
  intro j h
  let k := slotOffset i + j
  let p := (frame c.cpu).base + BitVec.ofNat 64 (32 + k)
  have bounds : 8 ≤ k ∧ k < 32 := by unfold k slotOffset; have := i.isLt; omega
  have loc : ((Crypto.BlsFp2AddStandard.X86_64.frame c.cpu).base + BitVec.ofNat 64 (slotOffset i)) +
      BitVec.ofNat 64 j = p := by
    unfold p k
    simp only [Crypto.BlsFp2AddStandard.X86_64.frame, frame, BitVec.ofNat_add]
    bv_omega
  rw [loc]
  have frameHit := caller_region_contains_offset _ c.stackExtent (32+k) (by change _ < 64; omega)
  have top : (regionSlice (frame c.cpu) 40 24).Contains p := by
    have eq : p = (regionSlice (frame c.cpu) 40 24).base + BitVec.ofNat 64 (k-8) := by
      have h := Nat.sub_add_cancel bounds.1
      unfold p regionSlice
      rw [BitVec.ofNat_add]
      have h2 := congrArg (BitVec.ofNat 64) h
      rw [BitVec.ofNat_add] at h2
      change _ + 8#64 = _ at h2
      bv_omega
    rw [eq]
    exact caller_region_contains_offset _
      (Crypto.HMACSHA256.regionSlice_valid _ 40 24 c.stackExtent (by change 64 ≤ 64; decide))
      _ (by change _ < 24; omega)
  have notLink : ¬ (regionSlice (frame c.cpu) 32 8).Contains p := fun hit =>
    regionSlices_disjoint _ 32 8 40 24 c.stackExtent (by decide) (by change 64 ≤ 64; decide) p ⟨hit,top⟩
  have held {n : Fin 3} {s : Cpu} (stage : Stage c n s) (ready : Ready c n s) :
      stage.out.mem.read p = s.mem.read p := by
    apply stage.unchanged
    · intro work
      rw [frame_shape ready] at work
      exact regionSlices_disjoint _ 0 32 40 24 c.stackExtent (by decide)
        (by change 64 ≤ 64; decide) p ⟨work,top⟩
    · intro out
      exact c.stackDst p ⟨frameHit,lane_member rfl c.dstExtent (ready.out ▸ out)⟩
  have c0 := invoke_memory (entered_position c) (p := p) notLink
  have c1 := invoke_memory (cross_position 1 (by decide) (r.low.position r.lowReady).1
    (r.low.position r.lowReady).2.1 (r.low.position r.lowReady).2.2
    (r.low.pointers (invoke_pointers sha base 0 (entered_pointers c.cpu)))) (p := p) notLink
  have a := r.low.pointers (invoke_pointers sha base 0 (entered_pointers c.cpu))
  have c2 := invoke_memory (cross_position 2 (by decide) (r.mid.position r.midReady).1
    (r.mid.position r.midReady).2.1 (r.mid.position r.midReady).2.2
    (r.mid.pointers (invoke_pointers sha base 1 (args_pointers 1 a)))) (p := p) notLink
  exact (held r.high r.highReady).trans (c2.trans ((held r.mid r.midReady).trans
    (c1.trans ((held r.low r.lowReady).trans c0))))

theorem Run.saved {sha : Bool} {base : Val} {c : Call sha base} (r : Run c) (i : Fin 6) :
    (returned r.high.out).regs.get (savedReg i) = c.cpu.regs.get (savedReg i) := by
  by_cases tracked : i.val < 3
  · let j : Fin 3 := ⟨i.val, tracked⟩
    have register : slotReg j = savedReg i := by
      unfold slotReg
      congr
    rw [← register, tail_slot]
    exact r.final_words j
  · have keeps {n : Fin 3} {s : Cpu} (stage : Stage c n s) :=
      (stage.result.saved i).trans (congrArg (fun st : Cpu => st.regs.get (savedReg i)) stage.placed)
    have across (n : Fin 3) (s : Cpu) : (argState n s).regs.get (savedReg i) = s.regs.get (savedReg i) := by
      fin_cases i <;> simp (config := {decide := true}) [argState,savedReg,Regs.get_set_ne]
    calc
      _ = r.high.out.regs.get (savedReg i) := tail_other _ i (by omega)
      _ = (invoked sha base 2 (argState 2 r.mid.out)).regs.get (savedReg i) := keeps r.high
      _ = (argState 2 r.mid.out).regs.get (savedReg i) := branch_preserves_reg _ _ _ _ _ (saved_not_sp i)
      _ = r.mid.out.regs.get (savedReg i) := across _ _
      _ = (invoked sha base 1 (argState 1 r.low.out)).regs.get (savedReg i) := keeps r.mid
      _ = (argState 1 r.low.out).regs.get (savedReg i) := branch_preserves_reg _ _ _ _ _ (saved_not_sp i)
      _ = r.low.out.regs.get (savedReg i) := across _ _
      _ = (invoked sha base 0 (entered c.cpu)).regs.get (savedReg i) := keeps r.low
      _ = (entered c.cpu).regs.get (savedReg i) := branch_preserves_reg _ _ _ _ _ (saved_not_sp i)
      _ = _ := entered_other _ i (by omega)

private theorem tail_stack (s : Cpu) :
    (returned s).regs.get .rsp = s.regs.get .rsp + 32#64 := by
  simp (config := {decide := true}) [returned, Crypto.BlsFp2AddStandard.X86_64.beforeReturn,
    Crypto.BlsFp2AddStandard.X86_64.reloads, Crypto.HMACSHA256.X86_64.restoreSlot,
    Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc]


theorem Run.state {sha : Bool} {base : Val} {c : Call sha base} (r : Run c) {e}
    (path : LinkedReplay (family sha base) (clipped c) c.cpu e r.high.out) :
    (returned r.high.out).ms = none ∧
      (returned r.high.out).rip = c.cpu.mem.readSize .q (outerLink c.cpu).base ∧
      (returned r.high.out).regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
      (returned r.high.out).regs.get .rax = 0#64 := by
  have sp := (r.high.position r.highReady).2.1
  refine ⟨r.high.result.live, (tail_return _).trans (return_word c path sp), ?_,
    (tail_status _).trans r.high.result.status⟩
  rw [tail_stack, sp]
  bv_omega

end Crypto.BlsFp6AddStandard.X86_64
