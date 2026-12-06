import Proofs.KzgBlobToPoly.X86Loop
import Proofs.KzgFrInverse.X86ReturnProof
import Proofs.KzgFrInverse.X86Return

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event platformState savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset frame_saved_word HmacRoutine)
open Crypto.Kzg.FrInverse.X86_64 (execute_return return_grants region_data)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted)
open Crypto.ARM64.Imported (caller_region_contains_offset)


theorem released_stack {base : Val} {c : Invocation base} {s : Cpu} (stack : s.regs.get .rsp = (c.cpu.regs.get .rsp - 56#64)) :
    s.regs.get .rsp + 8#64 = (savedArea c.cpu).base := by
  rw [stack, saved_base]
  change c.cpu.regs.get .rsp - 56#64 + 8#64 = c.cpu.regs.get .rsp - 48#64
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem restored_grants {base : Val} {c : Invocation base} {s : Cpu}
    (stack : s.regs.get .rsp = (c.cpu.regs.get .rsp - 56#64)) (live : s.ms = none) :
    WrapperGrants c.authority leave s := by
  have old := return_grants (a := c.authority) (savedArea c.cpu).base 0 s 8#64 live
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
        exact c.readable _ (.inl (.inr ⟨_, fixed, caller_region_contains_offset _ (c.fixedValid _ fixed) offset size⟩))
      · have h : j + 8 ≤ 48 := by omega
        exact region_data _ _ (saved_valid c) false
          (fun p hp => c.readable p (.inr (.inl (saved_inside c p hp)))) j 8 h)
  obtain ⟨⟨a, ha, ap⟩, ⟨⟨b, hb, bp⟩, ⟨⟨d, hd, dp⟩, ⟨⟨e, he, ep⟩,
    ⟨⟨f, hf, fp⟩, ⟨⟨g, hg, gp⟩, ⟨⟨h, hh, hp⟩, ⟨⟨i, hi, ip⟩, _⟩⟩⟩⟩⟩⟩⟩⟩ := old
  exact ⟨⟨a, ha, ap⟩, ⟨b, hb, bp⟩, ⟨d, hd, dp⟩, ⟨e, he, ep⟩,
    ⟨f, hf, fp⟩, ⟨g, hg, gp⟩, ⟨h, hh, hp⟩, ⟨i, hi, ip⟩, trivial⟩

def returned (s : Cpu) : Cpu := execute leave s

structure SerialResult {base : Val} (c : Invocation base) (out : Cpu) (events : List Event) : Prop where
  path : LinkedReplay (family base) c.authority c.cpu events out
  bounded : events.length ≤ 512 * c.n + 22
  status : out.regs.get .rax = BlobToPoly.status (inputs c)
  output : Progress c out (outputs c).length
  returned : out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
theorem finish {base : Val} {c : Invocation base} {s : Cpu} (site : ExitPoint c s)
    (progress : Progress c s (outputs c).length) :
    LinkedReplay (family base) c.authority s (wrapperEvents leave s) (returned s) ∧
      (returned s).rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
      (returned s).regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
      (returned s).ms = none ∧
      (∀ i : Fin 6, (returned s).regs.get (savedReg i) = c.cpu.regs.get (savedReg i)) ∧
      (returned s).regs.get .rax = s.regs.get .rax ∧ (returned s).mem = s.mem := by
  have released := released_stack site.stack
  have tag : linkArea c.cpu ∈ fixedRegions base c.cpu := by simp [fixedRegions]
  have link : s.mem.readSize .q (s.regs.get .rsp + 8#64 + 48#64) =
      c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) := by
    rw [released, saved_base, savedBase, BitVec.sub_add_cancel]
    have word := read_word_same (c.fixedValid _ tag) (off := 0) (by decide : 0 + 8 ≤ 8) (fun p held =>
      progress.frame p (fun stack => c.stackFixed _ tag p ⟨stack, held⟩)
        (fun output => c.outputFixed _ tag p ⟨output, held⟩))
    simpa [linkArea] using word
  have native := execute_return s 8#64 site.live (link.symm ▸ c.linkCanonical)
  have ran := wrapper_fragment (ops := leave) (by decide +kernel) (progress.resources.loaded .wrapper)
    (c.code .wrapper) site.pc native.2.2.2.1 (restored_grants site.stack site.live)
  refine ⟨ran, native.2.1.trans link, ?_, native.2.2.2.1, ?_, ?_, native.2.2.1⟩
  · change (returned s).regs.get .rsp = _
    rw [show (returned s).regs.get .rsp = _ from native.1, released, saved_base, savedBase,
      show (56#64 : Val) = 48#64 + 8#64 by rfl, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  · intro i
    rw [show (returned s).regs.get (savedReg i) = _ from native.2.2.2.2 i, released]
    have fits : savedOffset i + 8 ≤ 48 := by unfold savedOffset; have := i.isLt; omega
    have word := read_word_same (saved_valid c) fits progress.saved
    change s.mem.readSize .q ((savedArea c.cpu).base + BitVec.ofNat 64 (savedOffset i)) = _
    rw [word, entered_memory _ c.live, saved_base]
    exact frame_saved_word HmacRoutine.key c.cpu i
  · have run := Crypto.HMACSHA256.X86_64.return_run s 8#64 4 site.live (link.symm ▸ c.linkCanonical)
    change (returned s) = _ at run
    rw [run]
    simp [Crypto.HMACSHA256.X86_64.restoredState, Crypto.HMACSHA256.X86_64.readyReturn,
      Crypto.HMACSHA256.X86_64.returnSlots, Crypto.HMACSHA256.X86_64.restoreSlot,
      Crypto.HMACSHA256.X86_64.releaseFrame, Regs.get_set_ne]

theorem serial {base : Val} (c : Invocation base) : ∃ out events, SerialResult c out events := by
  obtain ⟨stop, events, result⟩ := loop c (initialized c) (progress_start c) (Nat.zero_le _)
  obtain ⟨last, returnedPC, stack, live, saved, status, memory⟩ := finish result.exit result.output
  have run := ((entry_path c).append result.path).append last
  refine ⟨returned stop, wrapperEvents enter c.cpu ++ events ++ wrapperEvents leave stop,
    run, ?_, status.trans result.status, result.output.with_memory memory,
    returnedPC, stack, live, saved, run.keeps_platform⟩
  simp only [List.length_append, wrapperEvents_length]
  have a : enter.length = 11 := by decide +kernel
  have b : leave.length = 8 := by decide +kernel
  have limit := result.budget
  omega

end Crypto.Kzg.BlobToPoly.X86_64
