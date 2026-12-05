import Proofs.KzgFrInverse.X86Output
import Proofs.KzgFrInverse.X86ReturnProof

noncomputable section

namespace Crypto.Kzg.FrInverse.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (returnCode savedBase savedOffset HmacRoutine frame_saved_word frame_saved_outside)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside)
open Crypto.X86_64 (Event byteView byteView_write64 savedReg)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open EthLib.Cryptography.Bls (Fr)

def powerReturned (s : Cpu) := execute (returnCode 72#64 4) (outputCopied s)
def serial (s : Cpu) := execute (returnCode 8#64 4) (powerReturned s)
def powerFinishEvents (s : Cpu) : List Event := publicEvents (returnCode 72#64 4) (outputCopied s)
def inverseFinishEvents (s : Cpu) : List Event := publicEvents (returnCode 8#64 4) (powerReturned s)

theorem Invocation.final_cells {base : Val} (c : Invocation base) (p : Val)
    (away : ¬(outputArea c.cpu).Contains p) (stack : ¬(totalStack c.cpu).Contains p) :
    (byteView (outputCopied c.cpu).mem).cells p = (byteView c.cpu.mem).cells p :=
  (c.output_keeps p away (fun hit => stack (c.inside_stack 0 112 (by decide) p hit))).trans (c.initial_memory p stack)

theorem Invocation.keeps_upper_stack {base : Val} (c : Invocation base) (off len : Nat)
    (fit : off + len ≤ 232) (high : 112 ≤ off) (p : Val) (hit : (regionSlice (totalStack c.cpu) off len).Contains p) :
    (byteView (outputCopied c.cpu).mem).cells p = (byteView (savedPowerFrame c.cpu).mem).cells p := by
  have stack := c.inside_stack off len fit p hit
  have away (lo width : Nat) (fits : lo + width ≤ 232) (below : lo + width ≤ 112) :
      ¬(regionSlice (totalStack c.cpu) lo width).Contains p :=
    fun seen => c.slice_disjoint lo width off len fits fit (Or.inl (below.trans high)) p ⟨seen, hit⟩
  exact (c.output_keeps p (fun seen => c.stackOutput p ⟨stack, seen⟩) (away 0 112 (by decide) (by decide))).trans
    ((copy32_frame (c.slice_valid 48 32 (by decide)) rfl c.one_copy_memory p (away 48 32 (by decide) (by decide))).trans
      (copy32_frame (c.slice_valid 80 32 (by decide)) rfl c.base_copy_memory p (away 80 32 (by decide) (by decide))))

theorem Invocation.power_link {base : Val} (c : Invocation base) :
    (outputCopied c.cpu).mem.readSize .q ((outputCopied c.cpu).regs.get .rsp + 72#64 + 48#64) =
      base + 26#64 := by
  have address : (outputCopied c.cpu).regs.get .rsp + 72#64 + 48#64 = (powerLink c.cpu).base + BitVec.ofNat 64 0 := by
    rw [c.output_regs.2.1]
    change (totalStack c.cpu).base + 48#64 + 72#64 + 48#64 = (totalStack c.cpu).base + 168#64 + 0#64
    simp only [BitVec.add_assoc, BitVec.add_zero]
    rfl
  rw [address]
  have kept := read64_in_region (powerLink c.cpu) (c.slice_valid 168 8 (by decide)) 0 (by change 8 ≤ 8; decide)
    (m := (outputCopied c.cpu).mem) (n := (entersPower c.cpu).mem) (by
      intro p hit
      apply (c.keeps_upper_stack 168 8 (by decide) (by decide) p hit).trans
      have outside : ¬(innerSaves c.cpu).Contains p := fun seen =>
        c.slice_disjoint 120 48 168 8 (by decide) (by decide) (Or.inl (by decide)) p ⟨seen, hit⟩
      have delta := caller_outside_delta _ (c.slice_valid 120 48 (by decide)) p outside
      change 48 ≤ (p - (powerSaved c.cpu).base).toNat at delta
      exact same_cell_of_read (frame_saved_outside HmacRoutine.entry _ p (c.saved_area_bases.2.symm ▸ delta)))
  rw [kept]
  have memory := congrArg Cpu.mem c.enters_effect
  change (entersPower c.cpu).mem = _ at memory
  rw [memory]
  change ((framed c.cpu).mem.writeSize .q ((totalStack c.cpu).base + 168#64) (base + 26#64)).readSize .q
    ((totalStack c.cpu).base + 168#64 + 0#64) = _
  rw [BitVec.add_zero]
  exact readSize_writeSize_q _ _ _

theorem Invocation.power_return_facts {base : Val} (c : Invocation base) :
    (powerReturned c.cpu).rip = base + 26#64 ∧
      (powerReturned c.cpu).regs.get .rsp = (totalStack c.cpu).base + 176#64 ∧
      (powerReturned c.cpu).mem = (outputCopied c.cpu).mem ∧ (powerReturned c.cpu).ms = none := by
  have can : canonical (base + 26#64) = true := ((c.codeAccess .inverse).code 26 (by decide +kernel)).1
  have facts := execute_return (outputCopied c.cpu) 72#64 c.output_regs.2.2 (c.power_link.symm ▸ can)
  refine ⟨facts.2.1.trans c.power_link, ?_, facts.2.2.1, facts.2.2.2.1⟩
  have pos : (powerReturned c.cpu).regs.get .rsp = (outputCopied c.cpu).regs.get .rsp + 72#64 + 56#64 := facts.1
  rw [pos, c.output_regs.2.1]
  change (totalStack c.cpu).base + 48#64 + 72#64 + 56#64 = _
  rw [BitVec.add_assoc, BitVec.add_assoc]
  rfl

theorem Invocation.power_return_trace {base : Val} (c : Invocation base) :
    LinkedReplay base c.authority (outputCopied c.cpu) (powerFinishEvents c.cpu) (powerReturned c.cpu) := by
  have grants : Crypto.Poly1305.X86_64.DataGrants c.authority (returnCode 72#64 4) (outputCopied c.cpu) := by
    apply return_grants (totalStack c.cpu).base 120 _ 72#64 c.output_regs.2.2
    · rw [c.output_regs.2.1]
      change (totalStack c.cpu).base + 48#64 + 72#64 = _
      rw [BitVec.add_assoc]
      rfl
    · decide
    · intro j _ _ fits
      exact c.stack_grant false j 8 (by omega)
  exact fragment_replay after_copy_checked c.output_regs.1
    (c.through_output.keeps_code (c.codeAccess .power) (c.code .power)) (c.codeAccess .power) grants c.power_return_facts.2.2.2

theorem Invocation.inverse_saved_word {base : Val} (c : Invocation base) (i : Fin 6) :
    (powerReturned c.cpu).mem.readSize .q
      ((inverseSaved c.cpu).base + BitVec.ofNat 64 (savedOffset i)) = c.cpu.regs.get (savedReg i) := by
  have bounded : savedOffset i + 8 ≤ 48 := by unfold savedOffset; have := i.isLt; omega
  rw [c.power_return_facts.2.2.1]
  have kept := read64_in_region (inverseSaved c.cpu) (c.slice_valid 184 48 (by decide)) (savedOffset i) bounded
    (m := (outputCopied c.cpu).mem) (n := (framed c.cpu).mem) (by
      intro p hit
      apply (c.keeps_upper_stack 184 48 (by decide) (by decide) p hit).trans
      have away (off len : Nat) (fit : off + len ≤ 184) : ¬(regionSlice (totalStack c.cpu) off len).Contains p :=
        fun seen => c.slice_disjoint off len 184 48 (by omega) (by decide) (Or.inl fit) p ⟨seen, hit⟩
      have inner := caller_outside_delta _ (c.slice_valid 120 48 (by decide)) p (away 120 48 (by decide))
      have link := caller_outside_delta _ (c.slice_valid 168 8 (by decide)) p (away 168 8 (by decide))
      change 48 ≤ (p - (powerSaved c.cpu).base).toNat at inner
      change 8 ≤ (p - ((totalStack c.cpu).base + 168#64)).toNat at link
      apply (same_cell_of_read (frame_saved_outside HmacRoutine.entry (entersPower c.cpu) p (c.saved_area_bases.2.symm ▸ inner))).trans
      have h := congrArg Cpu.mem c.enters_effect
      change (entersPower c.cpu).mem = _ at h
      rw [h, byteView_write64]
      exact write64_cells_outside _ _ _ _ link)
  exact kept.trans (c.saved_area_bases.1 ▸ frame_saved_word HmacRoutine.entry c.cpu i)

theorem Invocation.inverse_link {base : Val} (c : Invocation base) :
    (powerReturned c.cpu).mem.readSize .q ((powerReturned c.cpu).regs.get .rsp + 8#64 + 48#64) =
      c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) := by
  rw [c.power_return_facts.2.1, c.power_return_facts.2.2.1, BitVec.add_assoc, BitVec.add_assoc]
  have address : (totalStack c.cpu).base + (176#64 + (8#64 + 48#64)) = c.cpu.regs.get .rsp :=
    c.entry_stack_slots.1.symm
  rw [address]
  have read := read64_in_region (linkedReturn c.cpu) c.returnExtent 0 (by change 8 ≤ 8; decide)
    (m := (outputCopied c.cpu).mem) (n := c.cpu.mem) (by
      intro p h
      exact c.final_cells p (fun hit => c.outputReturn p ⟨hit, h⟩) (fun hit => c.returnSeparate p ⟨hit, h⟩))
  simpa only [linkedReturn, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using read

def serialEvents (s : Cpu) : List Event := (throughOutputEvents s ++ powerFinishEvents s) ++ inverseFinishEvents s

structure SerialResult {base : Val} (c : Invocation base) (s : Cpu) : Prop where
  pc : s.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  stack : s.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  preserved : ∀ i : Fin 6, s.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  result : (readLimbs s.mem (outputArea c.cpu).base).value = encodeValue (Fr.inverse (originalFr c.cpu))
  frame : ∀ p, ¬(totalStack c.cpu).Contains p → ¬(outputArea c.cpu).Contains p →
    (byteView s.mem).cells p = (byteView c.cpu.mem).cells p

theorem Invocation.inverse_return_facts {base : Val} (c : Invocation base) : SerialResult c (serial c.cpu) := by
  have facts := execute_return (powerReturned c.cpu) 8#64 c.power_return_facts.2.2.2 (c.inverse_link.symm ▸ c.returnTarget)
  have same : (serial c.cpu).mem = (outputCopied c.cpu).mem := facts.2.2.1.trans c.power_return_facts.2.2.1
  refine ⟨facts.2.1.trans c.inverse_link, ?_, ?_, ?_, ?_⟩
  · have ret : (serial c.cpu).regs.get .rsp = (powerReturned c.cpu).regs.get .rsp + 8#64 + 56#64 := facts.1
    rw [ret, c.power_return_facts.2.1, c.entry_stack_slots.1, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · intro i
    refine (facts.2.2.2.2 i).trans ?_
    have saved : (powerReturned c.cpu).regs.get .rsp + 8#64 = (inverseSaved c.cpu).base := by
      rw [c.power_return_facts.2.1, BitVec.add_assoc]
      rfl
    rw [saved]
    exact c.inverse_saved_word i
  · rw [same]
    exact c.output_value
  · intro p stack output
    rw [same]
    exact c.final_cells p output stack

theorem Invocation.inverse_return_trace {base : Val} (c : Invocation base) :
    LinkedReplay base c.authority (powerReturned c.cpu) (inverseFinishEvents c.cpu) (serial c.cpu) := by
  have run := c.through_output.append c.power_return_trace
  have grants : Crypto.Poly1305.X86_64.DataGrants c.authority (returnCode 8#64 4) (powerReturned c.cpu) := by
    apply return_grants (totalStack c.cpu).base 184 _ 8#64 c.power_return_facts.2.2.2
    · rw [c.power_return_facts.2.1, BitVec.add_assoc]
      rfl
    · decide
    · intro j lo js hi
      by_cases goes : j + 8 ≤ 232
      · exact c.stack_grant false j 8 goes
      · have last : j = 232 := by omega
        subst j
        rw [show BitVec.ofNat 64 232 = 232#64 from rfl, ← c.entry_stack_slots.1]
        have allow := region_data _ _ c.returnExtent false c.returnRead 0 8 (by change 8 ≤ 8; decide)
        simpa only [linkedReturn, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using allow
  have facts := execute_return (powerReturned c.cpu) 8#64 c.power_return_facts.2.2.2 (c.inverse_link.symm ▸ c.returnTarget)
  exact fragment_replay inverse_exit_checked c.power_return_facts.1
    (run.keeps_code (c.codeAccess .inverse) (c.code .inverse)) (c.codeAccess .inverse) grants facts.2.2.2.1

theorem Invocation.serial_trace {base : Val} (c : Invocation base) :
    LinkedReplay base c.authority c.cpu (serialEvents c.cpu) (serial c.cpu) :=
  (c.through_output.append c.power_return_trace).append c.inverse_return_trace

end Crypto.Kzg.FrInverse.X86_64
