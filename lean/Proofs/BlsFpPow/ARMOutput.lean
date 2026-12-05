import Proofs.BlsFpPow.ARMReturn
import Proofs.BlsFpPow.ARMSeeds

namespace Crypto.BlsFpPow.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.Kzg.FrInverse.ARM64 (subregion_member)

structure OutputResult {base : Word} (c : Invocation base) (s out : State) : Prop where
  value : readWords out.mem (outputArea c.cpu).base = readWords s.mem (slot c.cpu 0).base
  pc : out.pc = c.cpu.readReg64 .lr
  stack : out.sp = c.cpu.sp
  live : out.status = .Running
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)
  memory : ∀ p, ¬(fullStack c.cpu).Contains p → ¬(outputArea c.cpu).Contains p →
    out.mem.cells p = c.cpu.mem.cells p

def outputState (s : State) : State := runDecoded leave (runDecoded copy48 (runDecoded outputPointers s))

theorem output_source {base : Word} {c : Invocation base} {s : State} (frame : SeedFrame c s) :
    s.sp = (slot c.cpu 0).base := by
  rw [slot_base]
  change s.sp = localBase c.cpu + 0#64
  rw [BitVec.add_zero]
  exact frame.working.stack

theorem output_copy_access {base : Word} (c : Invocation base) {s : State} (frame : SeedFrame c s) :
    CopyAccess (runDecoded outputPointers s) (outputArea c.cpu).base (slot c.cpu 0).base := by
  have ptr := output_pointers s
  have w := frame.working.move ptr.memory ptr.stack
  have separated : (outputArea c.cpu).Disjoint (slot c.cpu 0) := fun p hit =>
    c.stackOutput p ⟨slot_in_stack c 0 hit.2, hit.1⟩
  refine ⟨c.validOutput, slot_valid c 0, .inr separated, ?_, ?_⟩
  · intro i
    exact w.stackRead _ (slot_valid c 0) (fun _ => slot_in_stack c 0) _ (by change _ ≤ 48; have := i.isLt; omega)
  · intro i
    rw [w.writable]
    exact caller_region_write _ _ c.validOutput c.outputWrite _ _ (by change _ ≤ 48; have := i.isLt; omega)

theorem output_return_area {base : Word} (c : Invocation base) {s mid out : State} (frame : SeedFrame c s)
    (ptr : CopyPointers s mid s.sp (s.readReg64 .x19) 8#64) {events : List InstructionObservation}
    (copy : LinkedExecution (imageAt base) mid events out)
    (effect : CopyResult mid out (outputArea c.cpu).base (slot c.cpu 0).base) : ReturnArea c out := by
  have w := frame.working.move ptr.memory ptr.stack
  refine ⟨effect.stack.trans w.stack, ?_, (frame.saved.same ptr.memory).output effect⟩
  intro i
  apply linked_keeps_read copy
  exact w.stackRead _ c.save_valid (fun _ h => subregion_member c.validStack (by change 848 + 96 ≤ 944; decide) h)
    _ (by change _ ≤ 96; have := i.isLt; omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5500000 in
theorem write_output_exact {base : Word} (c : Invocation base) {s : State} (frame : SeedFrame c s)
    (pc : s.pc = base + 404#64) (image : (imageAt base .wrapper).CodeLoaded s.mem) :
    ∃ events, LinkedExecution (imageAt base) s events (outputState s) ∧ OutputResult c s (outputState s) := by
  let ready := runDecoded outputPointers s
  let copied := runDecoded copy48 ready
  let out := runDecoded leave copied
  have ptr := output_pointers s
  have readyLive : ready.status = .Running := ptr.status.trans frame.active
  have readyPC : ready.pc = base + BitVec.ofNat 64 412 := by
    change (runDecoded outputPointers s).pc = _
    rw [ptr.pc, pc, BitVec.add_assoc]
    rfl
  have setupBytes : Checked 404 outputPointers := by decide +kernel
  obtain ⟨_, _, setup⟩ := wrapper_fragment setupBytes pc image readyLive
  have w := frame.working.move ptr.memory ptr.stack
  obtain ⟨_, copiedPath, copiedEffect⟩ := CopySite.output.execute readyPC readyLive (setup.keeps_code image)
    (output_copy_access c frame) (ptr.target.trans frame.destination) (ptr.source.trans (output_source frame))
  have pre := setup.append copiedPath
  have copiedPC : copied.pc = base + 436#64 := by
    change (runDecoded copy48 ready).pc = _
    rw [copiedEffect.pc, readyPC, BitVec.add_assoc]
    rfl
  have copiedLive : copied.status = .Running := copiedEffect.live.trans readyLive
  have readyRestore : ReturnArea c copied := output_return_area c frame ptr copiedPath copiedEffect
  obtain ⟨_, done, returned⟩ := return_path c readyRestore copiedPC copiedLive (pre.keeps_code image)
  refine ⟨_, pre.append done, ⟨?_, returned.pc, returned.sp, returned.status.trans copiedLive, returned.preserved, ?_⟩⟩
  · change readWords (runDecoded leave copied).mem _ = _
    rw [returned.memory, copiedEffect.words, ptr.memory]
  · intro p stack outside
    change (runDecoded leave copied).mem.cells p = _
    rw [returned.memory]
    exact (copiedEffect.unchanged p outside).trans (w.sameOutsideStack p stack)

theorem write_output {base : Word} (c : Invocation base) {s : State} (frame : SeedFrame c s)
    (pc : s.pc = base + 404#64) (image : (imageAt base .wrapper).CodeLoaded s.mem) :
    ∃ out events, LinkedExecution (imageAt base) s events out ∧ OutputResult c s out :=
  ⟨outputState s, write_output_exact c frame pc image⟩

end Crypto.BlsFpPow.ARM64
