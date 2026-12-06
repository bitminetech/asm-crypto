import Proofs.KzgShiftVals.X86Next
import Proofs.KzgFrInverse.X86ReturnProof
import Proofs.KzgFrInverse.X86Return

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView byteView_read64 savedReg)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset frame_saved_word HmacRoutine)
open Crypto.Kzg.FrInverse.X86_64 (execute_return return_grants region_data)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

theorem released_stack {base : Val} {c : Invocation base} {s : Cpu} (stack : s.regs.get .rsp = (powerArea c.cpu).base) :
    s.regs.get .rsp + 40#64 = (savedArea c.cpu).base := by
  rw [stack, saved_base]
  change c.cpu.regs.get .rsp - 88#64 + 40#64 = c.cpu.regs.get .rsp - 48#64
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem restored_grants {base : Val} {c : Invocation base} {s : Cpu}
    (stack : s.regs.get .rsp = (powerArea c.cpu).base) (live : s.ms = none) :
    WrapperGrants c.authority leave s := by
  have old := return_grants (a := c.authority) (savedArea c.cpu).base 0 s 40#64 live
    (by simpa only [BitVec.add_zero] using released_stack stack) (by decide) (by
      intro j start align fit
      change j + 8 ≤ 56 at fit
      by_cases last : j = 48
      · subst j
        have here : (savedArea c.cpu).base + BitVec.ofNat 64 48 = (linkArea c.cpu).base := by
          rw [saved_base]
          exact BitVec.sub_add_cancel _ _
        rw [here]
        have fixed : linkArea c.cpu ∈ fixedRegions base c.cpu := by simp [fixedRegions]
        intro p hp
        obtain ⟨offset, size, rfl⟩ := hp
        exact fixed_read c fixed _ (caller_region_contains_offset _ (c.fixedValid _ fixed) offset size)
      · have h : j + 8 ≤ 48 := by omega
        exact region_data _ _ (area_valid c (by decide : 88 + 48 ≤ 136)) false
          (fun p hp => c.readable p (.inr (.inl (saved_inside c p hp)))) j 8 h)
  obtain ⟨⟨a, ha, ap⟩, ⟨⟨b, hb, bp⟩, ⟨⟨d, hd, dp⟩, ⟨⟨e, he, ep⟩,
    ⟨⟨f, hf, fp⟩, ⟨⟨g, hg, gp⟩, ⟨⟨h, hh, hp⟩, ⟨⟨i, hi, ip⟩, _⟩⟩⟩⟩⟩⟩⟩⟩ := old
  exact ⟨⟨a, ha, ap⟩, ⟨b, hb, bp⟩, ⟨d, hd, dp⟩, ⟨e, he, ep⟩,
    ⟨f, hf, fp⟩, ⟨g, hg, gp⟩, ⟨h, hh, hp⟩, ⟨i, hi, ip⟩, trivial⟩

def returned (s : Cpu) : Cpu := execute leave (tested s)
def finishTrace (s : Cpu) : List Event := wrapperEvents testIndex s ++ wrapperEvents leave (tested s)

structure Returned {base : Val} (c : Invocation base) (s t : Cpu) : Prop where
  pc : t.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  stack : t.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  live : t.ms = none
  regs : ∀ i : Fin 6, t.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  memory : t.mem = s.mem

set_option maxRecDepth 12000 in
theorem finish_linked {base : Val} {c : Invocation base} {s : Cpu} (state : LoopAt c s c.n) :
    LinkedReplay base c.authority s (finishTrace s) (returned s) ∧ Returned c s (returned s) := by
  let t := tested s
  obtain ⟨target, regs, mem, live⟩ := branch_fields state
  have pc : t.rip = base + BitVec.ofNat 64 0x75 := by rw [target, if_neg (Nat.lt_irrefl _)]
  have stack : t.regs.get .rsp = (powerArea c.cpu).base :=
    (congrArg (Regs.get · .rsp) regs).trans state.stack
  have released := released_stack stack
  have fixed : linkArea c.cpu ∈ fixedRegions base c.cpu := by simp [fixedRegions]
  have link : t.mem.readSize .q (t.regs.get .rsp + 40#64 + 48#64) = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) := by
    rw [released, saved_base, savedBase, BitVec.sub_add_cancel, mem]
    have word := state.memory.read_word (c.fixedValid _ fixed) (fixed_untouched c fixed) 0 (by decide : 0 + 8 ≤ 8)
    simpa [linkArea] using word
  let out := returned s
  have terminal := execute_return t 40#64 live (link.symm ▸ c.linkCanonical)
  have rights : CodeAuthority x86Instructions base c.authority := ⟨c.code.code, c.code.separate⟩
  have branch := branch_path state
  have leavePath := wrapper_fragment (ops := leave) (by decide +kernel) (branch.keeps_code rights state.wrapper)
    rights pc terminal.2.2.2.1 (restored_grants stack live)
  refine ⟨branch.append leavePath, ⟨terminal.2.1.trans link, ?_, terminal.2.2.2.1, ?_, terminal.2.2.1.trans mem⟩⟩
  · change out.regs.get .rsp = _
    rw [show out.regs.get .rsp = _ from terminal.1, released, saved_base, savedBase,
      show (56#64 : Val) = 48#64 + 8#64 by rfl, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  · intro i
    rw [show out.regs.get (savedReg i) = _ from terminal.2.2.2.2 i, released, mem]
    have a : savedOffset i + 8 ≤ 48 := by unfold savedOffset; have := i.isLt; omega
    have atSaved : s.mem.readSize .q ((savedArea c.cpu).base + BitVec.ofNat 64 (savedOffset i)) =
        (entered c.cpu).mem.readSize .q ((savedArea c.cpu).base + BitVec.ofNat 64 (savedOffset i)) := by
      rw [byteView_read64, byteView_read64]
      apply read64_eq_of_cells
      intro j
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact state.saved _ (caller_region_contains_offset _ (area_valid c (by decide : 88 + 48 ≤ 136)) _
        (by change savedOffset i + j.val < 48; omega))
    change s.mem.readSize .q ((savedArea c.cpu).base + BitVec.ofNat 64 (savedOffset i)) = _
    rw [atSaved, entry_mem, saved_base]
    exact frame_saved_word HmacRoutine.entry c.cpu i

end Crypto.Kzg.ShiftVals.X86_64
