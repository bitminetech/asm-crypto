import Proofs.AES128GCMAD.X86ExpansionGeometry

namespace Crypto.AES128GCMAD.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.Poly1305.X86_64 (move move_effect)
open Crypto.X86_64 (Event read64_write64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.AES128CTR.X86_64 (DataGrants observations expandPC expandStack expandStackRegion expandScheduleRegion
  expand_access_of_regions expand_permissions_of_regions expand_observed expand_leaf_effect
  expandEvents executeExpand expandOutputSlot encryptReadPlanes expandBudget ExpandLayout ExpandLeafAccess)
open Crypto.AES128CTR (schedulePlanes)
open Crypto.AES128GCMAE.X86_64 (wrapperPC wrapper_pc_plus wrapperStack)

private theorem expansion_args (s : Cpu) (live : s.ms = none) :
    execute expansionArgs s = {s with
      regs := (s.regs.set .rdi (s.regs.get .rbx)).set .rsi (s.regs.get .rsp), rip := s.rip + 6#64} := by
  change step (move .rsi .rsp) (step (move .rdi .rbx) s) = _
  rw [move_effect _ _ _ live, move_effect _ _ _ (by exact live)]
  simp (config := {decide := true}) only [Regs.get_set_ne, BitVec.add_assoc, BitVec.reduceAdd]

theorem CallSite.entered (site : CallSite) {base : Val} {s : Cpu} (pc : s.rip = wrapperPC base site.offset)
    (live : s.ms = none) (valid : canonical (wrapperPC base site.target) = true) :
    step site.instruction s = {s with
      regs := s.regs.set .rsp (s.regs.get .rsp - 8#64),
      mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (wrapperPC base (site.offset + 5)),
      rip := wrapperPC base site.target} := by
  have dest : s.rip + 5#64 + site.displacement = wrapperPC base site.target := pc ▸ site.target_exact base
  have next : s.rip + 5#64 = wrapperPC base (site.offset + 5) := by rw [pc, wrapper_pc_plus]
  rw [CallSite.instruction, step_call_rel _ live (dest ▸ valid), dest, next]
  rfl

def expansionSetupEvents (base work : Val) : List Event :=
  [(wrapperPC base 0x4f, move .rdi .rbx, []), (wrapperPC base 0x52, move .rsi .rsp, []),
    (wrapperPC base 0x55, CallSite.expansion.instruction, [⟨true, work - 8#64, 8⟩])]

private theorem expansion_front_trace (s : Cpu) (live : s.ms = none) :
    observations expansionArgs s = [(s.rip, move .rdi .rbx, []), (s.rip + 3#64, move .rsi .rsp, [])] := by
  have code : expansionArgs = [move .rdi .rbx, move .rsi .rsp] := by decide +kernel
  rw [code, observations, move_effect _ _ _ live]
  rfl

set_option maxRecDepth 11000 in
set_option maxHeartbeats 3600000 in
theorem place_expansion {base : Val} (call : Invocation base) {guarded : Cpu} {events : List Event}
    (start : LinkedReplay (family base) call.authority call.cpu events guarded) (ready : OutputLengthChecked call guarded)
    (atBody : guarded.rip = wrapperPC base 0x4f) :
    let entry := step CallSite.expansion.instruction (execute expansionArgs guarded)
    ∃ obs, LinkedReplay (family base) call.authority guarded obs entry ∧ PlacedExpansion call entry ∧
      entry.mem = (Crypto.HMACSHA256.X86_64.pushedMemory call.cpu 6).writeSize .q
        (wrapperStack call.cpu - 8#64) (wrapperPC base 0x5a) ∧ obs = expansionSetupEvents base (wrapperStack call.cpu) := by
  let s := execute expansionArgs guarded
  let entry := step CallSite.expansion.instruction s
  have args := expansion_args guarded ready.live
  have live : s.ms = none := (congrArg Cpu.ms args).trans ready.live
  have sameSp : s.regs.get .rsp = wrapperStack call.cpu := by
    rw [show s = _ from args]
    simpa (config := {decide := true}) only [Regs.get_set_ne] using ready.stack
  have atCall : s.rip = wrapperPC base CallSite.expansion.offset := by
    rw [show s = _ from args, atBody, wrapper_pc_plus]
    rfl
  have data : DataGrants call.authority expansionArgs guarded := ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  have loaded := call.images.kept call.imagesAllowed start
  have prepare := wrapper_fragment checked_fragments.2.2.2.2.1 atBody (loaded .wrapper) (call.imagesAllowed .wrapper) data live
  have prior := start.append prepare
  have valid : canonical (wrapperPC base CallSite.expansion.target) = true := by
    have exactPC : wrapperPC base CallSite.expansion.target = (Image.cipher .expand).address base + BitVec.ofNat 64 0 := by
      simp [wrapperPC, CallSite.target, Image.address, aesBase, Crypto.AES128CTR.X86_64.CtrRoutine.address,
        Crypto.AES128CTR.X86_64.CtrRoutine.offset, Crypto.AES128CTR.X86_64.expandOffset, expandOffset,
        BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [exactPC]
    exact (call.imagesAllowed (.cipher .expand)).code 0 (by decide +kernel) |>.1
  have jump := CallSite.expansion.native atCall ((call.images.kept call.imagesAllowed prior) .wrapper)
    (call.imagesAllowed .wrapper) live valid (call_slot_write call sameSp)
  have effect := CallSite.expansion.entered atCall live valid
  have preparedArgs : WrapperArguments call.cpu s := by
    apply ready.arguments.kept
    intro r held
    rw [show s = _ from args]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at held
    rcases held with rfl | rfl | rfl | rfl | rfl <;> rfl
  have preparedCount : (s.regs.get .r15).toNat = call.sealed.bytes.size - 16 := by
    rw [show s = _ from args]
    exact ready.count
  have work : WorkRegisters call entry := by
    constructor
    · apply preparedArgs.kept
      intro r held
      rw [show entry = _ from effect]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at held
      rcases held with rfl | rfl | rfl | rfl | rfl <;> rfl
    · rw [show entry = _ from effect]
      exact preparedCount
  have callee : PlacedExpansion call entry := by
    refine ⟨(congrArg Cpu.ms effect).trans live, ?_, ?_, ?_, ?_, ?_, work⟩
    · rw [show entry = _ from effect]
      simp [wrapperPC, CallSite.target, expandPC, aesBase, Crypto.AES128CTR.X86_64.expandOffset,
        expandOffset, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    · rw [show entry = _ from effect, Regs.get_set_same, sameSp]
    · rw [show entry = _ from effect, Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rdi), show s = _ from args]
      simpa (config := {decide := true}) only [Regs.get_set_ne, Regs.get_set_same] using ready.arguments.key
    · rw [show entry = _ from effect, Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rsi), show s = _ from args]
      simpa (config := {decide := true}) only [Regs.get_set_ne, Regs.get_set_same] using ready.stack
    · rw [show entry = _ from effect, Regs.get_set_same, read64_write64]
      rfl
  refine ⟨_, prepare.append jump, callee, ?_, ?_⟩
  · change entry.mem = _
    rw [show entry = _ from effect, sameSp, show s = _ from args]
    exact congrArg (fun memory => memory.writeSize .q (wrapperStack call.cpu - 8#64) (wrapperPC base 0x5a)) ready.memory
  · rw [expansion_front_trace _ ready.live, atBody, wrapper_pc_plus, CallSite.event, atCall, sameSp]
    rfl

structure ExpansionResult {base : Val} (call : Invocation base) (entry out : Cpu) : Prop where
  returns : out.rip = wrapperPC base 0x5a
  rsp : out.regs.get .rsp = wrapperStack call.cpu
  live : out.ms = none
  work : WorkRegisters call out
  blocks : ∀ r : Fin 11, encryptReadPlanes out (wrapperStack call.cpu + BitVec.ofNat 64 (64 * r.val)) = schedulePlanes call.key r
  frame : ∀ p, ¬(expandStackRegion entry).Contains p → ¬(expandScheduleRegion entry).Contains p → out.mem.read p = entry.mem.read p

theorem expansion_key_bytes {base : Val} (call : Invocation base) {s : Cpu} {prior : List Event}
    (front : LinkedReplay (family base) call.authority call.cpu prior s) (placed : PlacedExpansion call s) :
    ∀ i : Fin 16, s.mem.read (s.regs.get .rdi + BitVec.ofNat 64 i.val) = call.key[i].toBitVec := by
  intro i
  rw [placed.key]
  have member := caller_region_contains_offset _ call.keyAccess.valid i.val i.isLt
  have readonly : ¬call.authority.writable (call.cpu.regs.get .rdi + BitVec.ofNat 64 i.val) := by
    intro write
    exact call.separate _ (call.permissions.write _ write) (.inl member)
  exact (front.keeps_unwritable _ readonly).trans (call.keyEncoding i)

attribute [local irreducible] executeExpand expandEvents

private theorem expansion_result {base : Val} (call : Invocation base) {s : Cpu}
    (placed : PlacedExpansion call s) (layout : ExpandLayout (aesBase base) s)
    (resume : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (access : ExpandLeafAccess (aesBase base) s)
    (encoded : ∀ i : Fin 16, s.mem.read (s.regs.get .rdi + BitVec.ofNat 64 i.val) = call.key[i].toBitVec) :
    ExpansionResult call s (executeExpand s) := by
  have effect := expand_leaf_effect (aesBase base) s call.key placed.live placed.pc resume access encoded
  refine ⟨effect.2.2.1.trans placed.resume, ?_, effect.2.2.2.1,
    placed.work.saved effect.2.2.2.2.1, ?_, ?_⟩
  · exact effect.2.1.trans (by rw [placed.rsp, BitVec.sub_add_cancel])
  · intro round
    simpa only [expandOutputSlot, placed.schedule] using effect.1 round
  · intro p offStack offOutput
    exact effect.2.2.2.2.2 p (caller_outside_delta _ layout.outputValid p offOutput)
      ((show 656 ≤ 664 by decide).trans (caller_outside_delta _ layout.stackValid p offStack))

set_option maxRecDepth 9500 in
set_option maxHeartbeats 3000000 in
theorem expand_key {base : Val} (call : Invocation base) {s : Cpu} {prior : List Event}
    (front : LinkedReplay (family base) call.authority call.cpu prior s) (placed : PlacedExpansion call s) :
    let out := executeExpand s
    LinkedReplay (family base) call.authority s (expandEvents s) out ∧ (expandEvents s).length ≤ expandBudget ∧
      ExpansionResult call s out := by
  let out := executeExpand s
  obtain ⟨regions, layout⟩ := expansion_geometry call placed
  have loaded := call.images.kept call.imagesAllowed front
  have encoded := expansion_key_bytes call front placed
  have resume : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true := by
    rw [placed.resume]
    exact (call.imagesAllowed .wrapper).code 0x5a (by decide +kernel) |>.1
  have access := expand_access_of_regions (aesBase base) s call.key layout placed.live placed.pc call.aesSpan (literals_kept call front) encoded
  have permissions := expand_permissions_of_regions (aesBase base) call.authority s regions call.literalsAllowed
  have observed := expand_observed (aesBase base) call.authority s call.key placed.live placed.pc resume
    access encoded permissions (cipher_images loaded) (cipher_rights call.imagesAllowed)
  exact ⟨cipher_path observed.1, observed.2, expansion_result call placed layout resume access encoded⟩

end Crypto.AES128GCMAD.X86_64
