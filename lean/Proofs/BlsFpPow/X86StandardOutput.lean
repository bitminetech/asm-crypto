import Proofs.BlsFpPow.X86StandardValue
import Proofs.BlsFpPow.X86ADXValue
import Proofs.KzgFrInverse.X86ReturnProof
import Proofs.X25519Invert.X86Platform

namespace Crypto.BlsFpPow.X86_64.Standard
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants DataPermitted leaWord)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X25519.Mul.X86_64 (publicEvents writes)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.BlsFpPow.X86_64 (localStack movingCopy writeArgs)
open Crypto.BlsFpPow.X86_64.Standard.StandardCall (ReadSame)

theorem output_sites (accelerated : Bool) :
    checkedFragment accelerated 651 writeArgs = true ∧
    checkedFragment accelerated 658 (movingCopy 6) = true := by
  cases accelerated <;> decide +kernel

theorem write_pointers (s : Cpu) (live : s.ms = none) :
    CopyPointers s (execute writeArgs s) (s.regs.get .rsp) (s.regs.get .rbx) 7 := by
  let ptr := step (leaWord .rcx .rsp 0#64 4) s
  have first := lea_word_effect s .rcx .rsp 0#64 4 live
  have next : ptr.ms = none := (congrArg Cpu.ms first).trans live
  have second := lea_word_effect ptr .rdx .rbx 0#64 3 next
  change CopyPointers s (step (leaWord .rdx .rbx 0#64 3) ptr) _ _ _
  rw [second, show ptr = _ from first]
  constructor
  · simp [Regs.get_set_same, Regs.get_set_ne _ _ _ _ (by decide : GPR.rdx ≠ .rcx)]
  · simp [Regs.get_set_same, Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rbx)]
  · intro r rcx rdx
    rw [Regs.get_set_ne _ _ _ _ (Ne.symm rdx), Regs.get_set_ne _ _ _ _ (Ne.symm rcx)]
  · rfl
  · exact live
  · change s.rip + 4#64 + 3#64 = _
    rw [BitVec.add_assoc]
    rfl

def writtenOutput (s : Cpu) : Cpu := execute (movingCopy 6) (execute writeArgs s)

def outputEvents (s : Cpu) : List Crypto.X86_64.Event :=
  publicEvents writeArgs s ++ publicEvents (movingCopy 6) (execute writeArgs s)

theorem copy_output_exact {accelerated : Bool} {base : Val} (c : Invocation accelerated base) {s : Cpu} (frame : TableFrame c s) (value : (slotWords c.cpu s 0).value = tableValue c c.exponentWords.value) (pc : s.rip = base + 651#64)
    (image : loaded (instructions accelerated) base s) :
    let out := writtenOutput s
    WrapperReplay accelerated base c.authority s (outputEvents s) out ∧
      out.rip = base + 742#64 ∧ out.ms = none ∧ out.regs.get .rsp = localStack c.cpu ∧
      (Crypto.BlsFpMul.X86_64.readLimbs out.mem (outputArea c.cpu).base).value = tableValue c c.exponentWords.value ∧
      ReadSame out.mem c.cpu.mem (returnArea c.cpu) ∧ SavedIntact c.cpu out.mem := by
  let ptr := execute writeArgs s
  let out := execute (movingCopy 6) ptr
  have setup := write_pointers s frame.active
  have atCopy : ptr.rip = base + BitVec.ofNat 64 658 := by rw [setup.pc, pc, BitVec.add_assoc]; rfl
  have source : ptr.regs.get .rcx = (slot c.cpu 0).base := by
    rw [setup.source, frame.stack, slot_address, show BitVec.ofNat 64 (48 * (0 : Slot).val) = 0#64 from rfl,
      BitVec.add_zero]
  have target : ptr.regs.get .rdx = (outputArea c.cpu).base := setup.destination.trans frame.output
  have setupGrants : DataGrants c.authority writeArgs s := ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  have front := replay_fragment_events (output_sites accelerated).1 pc image c.wrapperRights setupGrants setup.active
  have apart : (slot c.cpu 0).Disjoint (outputArea c.cpu) :=
    fun p h => c.stackOutput p ⟨slot_in_frame c 0 h.1, h.2⟩
  obtain ⟨copy, result⟩ := copy_moving_region_exact (output_sites accelerated).2 atCopy
    (front.keeps_code c.wrapperRights image) c.wrapperRights
    (slot c.cpu 0) (outputArea c.cpu) rfl rfl (slot_valid c 0) c.outputExtent apart
    (fun p h => c.stackRead p (slot_in_frame c 0 h)) c.outputWrite setup.active source target
  have moved : Seeded ptr out (slot c.cpu 0) (outputArea c.cpu) 84#64 :=
    ⟨result.memory, result.active, result.pc, result.preserved⟩
  have stack := (result.preserved .rsp (by decide) (by decide) (by decide)).trans
    ((setup.other .rsp (by decide) (by decide)).trans frame.stack)
  refine ⟨front.append copy, ?_, result.active, stack, ?_, ?_, ?_⟩
  · change out.rip = _
    rw [result.pc, atCopy, BitVec.add_assoc]
    rfl
  · change (Crypto.BlsFpMul.X86_64.readLimbs out.mem (outputArea c.cpu).base).value = _
    rw [seed_writes moved, setup.memory]
    exact value
  · intro p inside
    have apart : ¬(outputArea c.cpu).Contains p := fun h => c.outputReturn p ⟨h, inside⟩
    have old := frame.external.on c.stackReturn p inside
    have remains := seed_preserves_byte moved rfl c.outputExtent p apart
    rw [setup.memory] at remains
    exact remains.trans old
  · have outSaved : (outputArea c.cpu).Disjoint (savedArea c.cpu) := by
      intro p h
      have within := regionSlice_inside (Crypto.BlsFpPow.X86_64.Standard.frame c.cpu) 888 48 c.frame_valid (by change 888 + 48 ≤ 936; decide) p h.2
      exact c.stackOutput p ⟨within, h.1⟩
    exact seed_preserves_saved c moved rfl c.outputExtent outSaved (by rw [setup.memory]; exact frame.saved)

theorem copy_output {accelerated : Bool} {base : Val} (c : Invocation accelerated base) {s : Cpu} (frame : TableFrame c s) (value : (slotWords c.cpu s 0).value = tableValue c c.exponentWords.value) (pc : s.rip = base + 651#64)
    (image : loaded (instructions accelerated) base s) :
    ∃ out events, WrapperReplay accelerated base c.authority s events out ∧
      out.rip = base + 742#64 ∧ out.ms = none ∧ out.regs.get .rsp = localStack c.cpu ∧
      (Crypto.BlsFpMul.X86_64.readLimbs out.mem (outputArea c.cpu).base).value = tableValue c c.exponentWords.value ∧
      ReadSame out.mem c.cpu.mem (returnArea c.cpu) ∧ SavedIntact c.cpu out.mem := by
  obtain ⟨path, value⟩ := copy_output_exact c frame value pc image
  exact ⟨_, _, path, value⟩

theorem drop_workspace {accelerated : Bool} {base : Val} (c : Invocation accelerated base) {s : Cpu}
    (sp : s.regs.get .rsp = localStack c.cpu) :
    s.regs.get .rsp + 824#64 = (frame c.cpu).base + BitVec.ofNat 64 888 := by
  rw [sp]
  change c.cpu.regs.get .rsp - 48#64 - 824#64 + 824#64 =
    c.cpu.regs.get .rsp - 936#64 + 888#64
  bv_omega

end Crypto.BlsFpPow.X86_64.Standard
