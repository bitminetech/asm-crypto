import Proofs.P256PointDouble.X86Resources

namespace Crypto.P256.PointDouble.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (DataByte byteView byteView_read64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.P256.PointLoad.X86_64 (FieldEffect fieldCode)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.ModAdd (Words)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxRecDepth 18000
set_option maxHeartbeats 9500000

private theorem readonly_table {base : Val} {rights : Authority} {s t : Cpu} {events}
    (work : Resources base rights s) (run : LinkedReplay (family base) rights s events t) :
    (readLimbs (byteView t.mem) (s.regs.get .r15)).value = prime ∧
      (t.mem.readSize .q (s.regs.get .r15 + 32#64)).toNat = 1 := by
  have stable (p : Val) (inside : (modulusRegion s).Contains p) :
      (byteView t.mem).cells p = (byteView s.mem).cells p :=
    byte_cells _ _ _ (run.keeps_unwritable p (work.modulusReadonly p inside))
  have words := Crypto.P256.PointLoad.read_limbs_on work.modulusValid stable 0 (by change 0 + 32 ≤ 40; decide)
  have inv := Crypto.P256.PointLoad.read_word_on work.modulusValid stable 32 (by change 32 + 8 ≤ 40; decide)
  have mass : readLimbs (byteView t.mem) (s.regs.get .r15) = readLimbs (byteView s.mem) (s.regs.get .r15) := by
    simpa only [modulusRegion, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using words
  refine ⟨(congrArg Words.value mass).trans work.modulus, ?_⟩
  rw [byteView_read64]
  change (byteView t.mem).read64 (s.regs.get .r15 + 32#64) = _ at inv
  rw [inv, ← byteView_read64]
  exact work.inverseWord

private theorem child_permissions {base : Val} {rights : Authority} {i : CallIndex} {s : Cpu}
    (site : s.rip = base + BitVec.ofNat 64 (argumentOffset i))
    (work : Resources base rights s) (live : s.ms = none) :
    let ready := execute (arguments (operation i)) s
    PermittedAccesses rights ready (jump i) (callEvent i ready).2.2 := by
  let ready := execute (arguments (operation i)) s
  have prep : Prepared (operation i) s ready := prepare _ _ live
  have advance : ∀ j : CallIndex, argumentOffset j + (((arguments (operation j)).map Instr.len).sum) = callOffset j :=
    by decide +kernel
  have branchPC : ready.rip = base + BitVec.ofNat 64 (callOffset i) := by
    rw [prep.pc, site, BitVec.add_assoc, ← BitVec.ofNat_add, advance i]
  refine ⟨?_, ?_⟩
  · rintro p ⟨off, inside, rfl⟩
    change off < 5 at inside
    rw [branchPC, BitVec.add_assoc, ← BitVec.ofNat_add]
    have fits : ∀ j : CallIndex, callOffset j + 5 ≤ Crypto.Keccak256.byteLength image := by decide +kernel
    exact work.parentExec.code _ (by have := fits i; omega)
  · intro observed member p inside
    have eq : observed = ⟨true, ready.regs.get .rsp - 8#64, 8⟩ := List.mem_singleton.mp member
    subst observed
    have access := work.windows.linkWrite
    unfold callLink at access
    rw [prep.stack] at inside ⊢
    exact access p inside

theorem start_call {base : Val} {rights : Authority} {i : CallIndex} {s : Cpu}
    (site : s.rip = base + BitVec.ofNat 64 (argumentOffset i)) (live : s.ms = none)
    (work : Resources base rights s)
    (left : values s (operation i).left < prime) (right : values s (operation i).right < prime) :
    CallGrants base rights i s := by
  let ready := execute (arguments (operation i)) s
  have prep : Prepared (operation i) s ready := prepare _ _ live
  have targets := work.canonical i
  have entry := entered_effect base i s live site targets.1
  obtain ⟨events, args⟩ := argument_replay i site work.parent work.parentExec live
  have atBranch : ready.rip = base + BitVec.ofNat 64 (callOffset i) := by
    have advance : ∀ j : CallIndex, argumentOffset j + (((arguments (operation j)).map Instr.len).sum) = callOffset j :=
      by decide +kernel
    rw [prep.pc, site, BitVec.add_assoc, ← BitVec.ofNat_add, advance i]
  have readyImage := (parent_linked args).keeps_code
    (⟨work.parentExec.code, work.parentExec.separate⟩ : Crypto.X86_64.Linked.CodeAuthority image base rights) work.parent
  have grants := child_permissions site work live
  have head : LinkedReplay (family base) rights s _ (entered i s) :=
    (parent_linked args).append (call_linked i prep.live (jump_fetch i atBranch readyImage) grants)
  obtain ⟨inputs, table⟩ := derive_inputs entry work head.keeps_unwritable left right
  have returns : canonical ((entered i s).mem.readSize .q ((entered i s).regs.get .rsp)) = true := by
    rw [entry.link]
    exact targets.2
  obtain ⟨_, effect⟩ := field_effect (operation i).kind (entered i s) inputs entry.live returns
  have childImage := head.keeps_code
    (⟨(work.childExec (operation i).kind).code, (work.childExec (operation i).kind).separate⟩ :
      Crypto.X86_64.Linked.CodeAuthority (fieldImage (operation i).kind) (branchTarget base i) rights)
    (work.child (operation i).kind)
  exact ⟨site, live, targets.1, targets.2, work.parent, work.parentExec, grants,
    childImage, work.childExec _, derive_data entry work.windows inputs effect.live, inputs,
    work.geometry, child_stack entry work, table⟩

theorem resources_after {base : Val} {rights : Authority} {i : CallIndex} {s : Cpu} {events} {words : Words}
    (work : Resources base rights s) (grants : CallGrants base rights i s)
    (entry : Entered base i s (entered i s))
    (run : LinkedReplay (family base) rights s events (performed i s))
    (effect : FieldEffect (operation i).kind (entered i s) (performed i s) words) :
    Resources base rights (performed i s) := by
  let t := performed i s
  have stack : t.regs.get .rsp = s.regs.get .rsp := by rw [effect.stack, entry.stack]; bv_omega
  have modulus : t.regs.get .r15 = s.regs.get .r15 := effect.constants.trans entry.parentModulus
  have returns : canonical ((entered i s).mem.readSize .q ((entered i s).regs.get .rsp)) = true := by
    rw [entry.link]; exact grants.returns
  have coeff : t.regs.get .r14 = s.regs.get .r14 :=
    (keeps_coefficient _ _ grants.operands entry.live returns).trans entry.parentCoefficient
  have ptr (slot : Slot) : argumentAddress t slot = argumentAddress s slot := by
    simp only [argumentAddress, stack, coeff]
  have slots (slot : Slot) : slotRegion t slot = slotRegion s slot := by simp only [slotRegion, ptr]
  have frame : childFrame t = childFrame s := by simp only [childFrame, callScratch, stack]
  have scratch : callScratch t = callScratch s := by simp only [callScratch, stack]
  have link : callLink t = callLink s := by simp only [callLink, stack]
  have table : modulusRegion t = modulusRegion s := by simp only [modulusRegion, modulus]
  have tableWords := readonly_table work run
  have parent : Crypto.X86_64.FieldReplay.loaded image base t :=
    run.keeps_code ⟨work.parentExec.code, work.parentExec.separate⟩ work.parent
  have child k : Crypto.X86_64.LocalReplay.loaded (fieldImage k) (base + BitVec.ofInt 64 (target k)) t :=
    run.keeps_code ⟨(work.childExec k).code, (work.childExec k).separate⟩ (work.child k)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, frame.symm ▸ work.childValid,
    scratch.symm ▸ work.scratchValid, link.symm ▸ work.linkValid, ?_, ?_, ?_,
    ?_, table.symm ▸ work.modulusValid, ?_, ?_, ?_, ?_, parent, work.parentExec, child, work.childExec, work.canonical⟩
  · intro slot; rw [slots]; exact work.geometry.valid slot
  · intro j k distinct; rw [slots, slots]; exact work.geometry.disjoint j k distinct
  · intro slot off width fits; rw [ptr]; exact work.windows.slotsRead slot off width fits
  · intro slot off width writable fits; rw [ptr]; exact work.windows.slotsWrite slot off width writable fits
  · intro off width fits; rw [modulus]; exact work.windows.modulusRead off width fits
  · intro off fits; rw [scratch]; exact work.windows.scratchRead off fits
  · intro off fits; rw [scratch]; exact work.windows.scratchWrite off fits
  · rw [link]; exact work.windows.linkRead
  · rw [link]; exact work.windows.linkWrite
  · intro j; rw [frame, slots]; exact work.childSlots j
  · intro j; rw [scratch, slots]; exact work.scratchSlots j
  · intro j; rw [link, slots]; exact work.linkSlots j
  · rw [scratch, table]; exact work.scratchModulus
  · intro j localSlot; rw [slots, table]; exact work.modulusSeparate j localSlot
  · intro p hit; exact work.modulusReadonly p (table ▸ hit)
  · rw [modulus]; exact tableWords.1
  · rw [modulus]; exact tableWords.2

end Crypto.P256.PointDouble.X86_64
