import Proofs.AES128GCMAD.X86CheckTag
import Proofs.AES128CTR.X86FrameTrace

namespace Crypto.AES128GCMAD.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (savedBase pushedMemory returnCode)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.AES128CTR.X86_64 (observations caller_return_public encrypt4_pushes_outside)
open Crypto.AES128GCMAE.X86_64 (wrapperPC wrapperStack wrapperReturn wrapper_return_effect callStack returnSlot
  WrapperReturnResult saved_address wrapperOutputCapacity)
open Crypto.Reference (gcmAD_wrongTag)

theorem outside_stack_work {base : Val} (call : Invocation base) (p : Val)
    (away : ¬(callStack call.cpu).Contains p) : ¬(workingRegion call.cpu).Contains p :=
  fun h => away ((stack_slot call 0 1488 (by decide)).2 p h)

theorem saved_words {base : Val} (call : Invocation base) {s : Cpu} {events : List Event}
    (path : LinkedReplay (family base) call.authority call.cpu events s)
    (saved : ∀ p, (regionSlice (callStack call.cpu) 1488 48).Contains p → s.mem.read p = (pushedMemory call.cpu 6).read p) :
    ∀ (i : Fin 7) (j : Fin 8),
      let p := savedBase call.cpu + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
      s.mem.read p = (pushedMemory call.cpu 6).read p := by
  intro i j
  let p := savedBase call.cpu + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
  by_cases stored : i.val < 6
  · have here : (regionSlice (callStack call.cpu) 1488 48).Contains p := by
      have term := caller_region_contains_offset _ (stack_slot call 1488 48 (by decide)).1 (8 * i.val + j.val)
        (by change 8 * i.val + j.val < 48; have := j.isLt; omega)
      simpa only [p, regionSlice, saved_address, BitVec.ofNat_add, BitVec.add_assoc] using term
    exact saved p here
  · have last : i.val = 6 := by have := i.isLt; omega
    have position : p = call.cpu.regs.get .rsp + BitVec.ofNat 64 j.val := by
      dsimp [p]
      rw [last, show (BitVec.ofNat 64 (8 * 6)) = 48#64 from rfl]
      exact congrArg (· + BitVec.ofNat 64 j.val) (BitVec.sub_add_cancel _ _)
    have here : (returnSlot call.cpu).Contains p := by
      rw [position]
      exact caller_region_contains_offset _ call.returnAccess.valid j.val j.isLt
    have readonly : ¬call.authority.writable p := fun hit =>
      call.separate p (call.permissions.write p hit) (.inr (.inr (.inr (.inr (.inl here)))))
    have outside : 48 ≤ (p - savedBase call.cpu).toNat := by
      have delta : (p - savedBase call.cpu).toNat = 48 + j.val := by
        change (savedBase call.cpu + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val - savedBase call.cpu).toNat = _
        rw [last, BitVec.add_assoc, ← BitVec.ofNat_add, Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by have := j.isLt; omega : 8 * 6 + j.val < 2 ^ 64)]
      omega
    exact (path.keeps_unwritable p readonly).trans (encrypt4_pushes_outside _ _ outside).symm

set_option maxRecDepth 10000 in
theorem finish_wrapper {base : Val} (call : Invocation base) {s : Cpu} {prior : List Event}
    (start : LinkedReplay (family base) call.authority call.cpu prior s) (pc : s.rip = wrapperPC base exitOffset)
    (live : s.ms = none) (stack : s.regs.get .rsp = wrapperStack call.cpu)
    (saved : ∀ p, (regionSlice (callStack call.cpu) 1488 48).Contains p → s.mem.read p = (pushedMemory call.cpu 6).read p) :
    LinkedReplay (family base) call.authority s (observations (returnCode 824#64 7) s) (wrapperReturn s) ∧
      WrapperReturnResult call.cpu s (wrapperReturn s) := by
  have abi := wrapper_return_effect call.cpu s live stack call.link (saved_words call start saved)
  have image := (call.images.kept call.imagesAllowed start) .wrapper
  exact ⟨wrapper_fragment checked_fragments.2.2.2.2.2.2.2.2.2.2.2.2.2 pc image (call.imagesAllowed .wrapper)
    (return_grants call s live stack) abi.live, abi⟩

theorem wrong_tag_result {base : Val} (call : Invocation base) {s : Cpu} {prior : List Event}
    (start : LinkedReplay (family base) call.authority call.cpu prior s) (tag : AfterTag call s)
    (hasTag : 16 ≤ call.sealed.bytes.size) (room : 24 + (call.sealed.bytes.size - 16) ≤ (wrapperOutputCapacity call.cpu).toNat)
    (wrong : ¬matched call) :
    LinkedReplay (family base) call.authority s (observations (returnCode 824#64 7) s) (wrapperReturn s) ∧
      Result call (wrapperReturn s) := by
  have noWrite : call.reference = (3, none) := gcmAD_wrongTag _ _ _ _ _ hasTag room wrong
  have pc : s.rip = wrapperPC base exitOffset := by simpa only [if_neg wrong] using tag.pc
  have saved (p : Val) (here : (regionSlice (callStack call.cpu) 1488 48).Contains p) :
      s.mem.read p = (pushedMemory call.cpu 6).read p :=
    tag.state.frame p (fun hit => regionSlices_disjoint _ 0 1488 1488 48 call.stackAccess.valid (by decide)
        (by change 1488 + 48 ≤ 1536; decide) p ⟨hit, here⟩)
  obtain ⟨tail, abi⟩ := finish_wrapper call start pc tag.state.live tag.state.stack saved
  refine ⟨tail, ⟨abi.link, abi.stack, abi.live, abi.registers, (start.append tail).keeps_platform, ?_, ?_, ?_⟩⟩
  · rw [abi.status, tag.status, noWrite]
  · intro value output
    rw [noWrite] at output
    contradiction
  · intro p _ offStack _
    rw [abi.memory, tag.state.frame p (outside_stack_work call p offStack)]
    exact encrypt4_pushes_outside _ _ (outside_saved call p offStack)

end Crypto.AES128GCMAD.X86_64
