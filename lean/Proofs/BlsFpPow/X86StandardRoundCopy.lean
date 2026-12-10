import Proofs.BlsFpPow.X86StandardRoundProduct
import Proofs.BlsFpPow.X86ADXRoundProduct

namespace Crypto.BlsFpPow.X86_64.Standard
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (leaWord lea_word_effect DataGrants)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.BlsFpPow.X86_64 (movingCopy)

def roundCopyPointers : List Instr :=
  [leaWord .rcx .rsp 48#64 5, leaWord .rdx .rsp 0#64 4]

theorem round_copy_sites (accelerated : Bool) :
    checkedFragment accelerated 548 roundCopyPointers = true ∧
    checkedFragment accelerated 557 (movingCopy 6) = true := by
  cases accelerated <;> decide +kernel

theorem round_copy_grants (a : Authority) (s : Cpu) : DataGrants a roundCopyPointers s :=
  ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

theorem round_copy_pointers (s : Cpu) (live : s.ms = none) :
    CopyPointers s (execute roundCopyPointers s) (s.regs.get .rsp + 48#64) (s.regs.get .rsp) 9 := by
  let mid := step (leaWord .rcx .rsp 48#64 5) s
  have first := lea_word_effect s .rcx .rsp 48#64 5 live
  have second := lea_word_effect mid .rdx .rsp 0#64 4 ((congrArg Cpu.ms first).trans live)
  change CopyPointers s (step (leaWord .rdx .rsp 0#64 4) mid) _ _ _
  rw [second, show mid = _ from first]
  constructor
  · simp [Regs.get_set_same, Regs.get_set_ne _ _ _ _ (by decide : GPR.rdx ≠ .rcx)]
  · simp [Regs.get_set_same, Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rsp)]
  · intro r rcx rdx
    simp [Regs.get_set_ne _ _ _ _ rcx.symm, Regs.get_set_ne _ _ _ _ rdx.symm]
  · rfl
  · exact live
  · simp [BitVec.add_assoc]

def roundCopy (s : Cpu) := execute (movingCopy 6) (execute roundCopyPointers s)
def roundCopyEvents (s : Cpu) :=
  publicEvents roundCopyPointers s ++ publicEvents (movingCopy 6) (execute roundCopyPointers s)

theorem round_copy_exact {accelerated : Bool} {base : Val} (c : Invocation accelerated base) {s : Cpu}
    (current : ActiveAccumulator c s 1 power) (pc : s.rip = base + 548#64)
    (code : loaded (instructions accelerated) base s) :
    WrapperReplay accelerated base c.authority s (roundCopyEvents s) (roundCopy s) ∧
      Accumulator c (roundCopy s) power ∧ (roundCopy s).rip = base + 641#64 ∧
      (roundCopy s).regs.get .r12 = s.regs.get .r12 := by
  let mid := execute roundCopyPointers s
  have setup := round_copy_pointers s current.frame.active
  have next : mid.rip = base + BitVec.ofNat 64 557 := by rw [setup.pc, pc, BitVec.add_assoc]; rfl
  have src : mid.regs.get .rcx = (slot c.cpu 1).base := by
    rw [setup.source, current.frame.stack, slot_address]
    rfl
  have dst : mid.regs.get .rdx = (slot c.cpu 0).base := by
    rw [setup.destination, current.frame.stack, slot_address]
    simp
  have before := replay_fragment_events (round_copy_sites accelerated).1 pc code c.wrapperRights
    (round_copy_grants c.authority s) setup.active
  have apart : (slot c.cpu 1).Disjoint (slot c.cpu 0) :=
    fun p hit => slot_separate c 0 1 (by decide) p ⟨hit.2, hit.1⟩
  obtain ⟨after, result⟩ := copy_moving_region_exact (round_copy_sites accelerated).2 next
    (before.keeps_code c.wrapperRights code) c.wrapperRights
    (slot c.cpu 1) (slot c.cpu 0) rfl rfl (slot_valid c 1) (slot_valid c 0) apart
    (fun p h => c.stackRead p (slot_in_frame c 1 h)) (fun p h => c.stackWrite p (slot_in_frame c 0 h))
    setup.active src dst
  have copy : Seeded s (roundCopy s) (slot c.cpu 1) (slot c.cpu 0) 93#64 := by
    refine ⟨?_, result.active, ?_, ?_⟩
    · rw [roundCopy, result.memory, setup.memory]
    · rw [roundCopy, result.pc, setup.pc, BitVec.add_assoc]; rfl
    · intro r ar cr dr
      exact (result.preserved r ar cr dr).trans (setup.other r cr dr)
  have frame : TableFrame c (roundCopy s) :=
    ⟨(copy.held .rsp (by decide) (by decide) (by decide)).trans current.frame.stack,
      copy.active, (copy.held .rbx (by decide) (by decide) (by decide)).trans current.frame.output,
      (copy.held .rbp (by decide) (by decide) (by decide)).trans current.frame.exponent,
      seed_outside c copy current.frame.external,
      seed_preserves_saved c copy rfl (slot_valid c 0) (slot_saved_separate c 0) current.frame.saved⟩
  refine ⟨before.append after, ⟨frame, ?_, ?_⟩, ?_,
    copy.held .r12 (by decide) (by decide) (by decide)⟩
  · exact (congrArg Crypto.BlsFpNeg.Words.value (seed_writes copy)).trans current.value
  · intro i positive
    exact (congrArg Crypto.BlsFpNeg.Words.value (seed_saved_slot c copy
      (small_slot_digit_separate c 0 (by decide) i positive))).trans (current.entries i positive)
  · rw [copy.pc, pc, BitVec.add_assoc]; rfl

end Crypto.BlsFpPow.X86_64.Standard
