import Proofs.Ed25519Hash.X86FinalChild

namespace Crypto.Ed25519.Hash.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event savedReg platformState read64_write64)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (store64_outside)
open Crypto.SHA512Block.X86_64 (seedDecode blockObservation MachineSeedAccess seedReplay_observed)
open Crypto.Ed25519.PublicKey.X86_64 (checkedFragment observedDataGrants fragmentPlacement_fromText fragmentDataGrants_fromObservations)

def callerLink (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩

structure ReturnMemory (profile : LinkProfile) (base : Val) (rights : Authority) (s : Cpu) : Prop where
  linkValid : (callerLink s).Valid
  linkFrame : (callerLink s).Disjoint (openingFrame s)
  linkOutput : (callerLink s).Disjoint (outputRegion s)
  linkRead : ∀ p, (callerLink s).Contains p → canonical p = true ∧ rights.readable p
  target : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  outputWrapper : (outputRegion s).Disjoint (wrapperRegion profile base)

private def exitEvents (pc sp : Val) : List Event :=
  [(pc, ⟨.bin .add .q (.reg .rsp) (.imm 312#64), 7⟩, []),
   (pc + 7#64, ⟨.pop .q (.reg .rbp), 1⟩, [⟨false, sp + 312#64, 8⟩]),
   (pc + 8#64, ⟨.pop .q (.reg .rbx), 1⟩, [⟨false, sp + 320#64, 8⟩]),
   (pc + 9#64, ⟨.ret, 1⟩, [⟨false, sp + 328#64, 8⟩])]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem exitObserved (s : Cpu) (live : s.ms = none) :
    blockObservation wrapperReturn s = exitEvents s.rip (s.regs.get .rsp) := by
  simp (config := {decide := true}) [wrapperReturn, exitEvents, blockObservation,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, step, Cpu.stopped, live,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg, Cpu.readMem, Cpu.writeMem,
    Cpu.setFlags, Cpu.popValue, Flags.addResult, Ea.addr, Ea.offset, Value.writeView, Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc]

private theorem originalLink {profile base rights s stage value events final}
    (mem : ReturnMemory profile base rights s) (r : FinalReturned profile base rights s stage value events final) :
    final.mem.readSize .q (final.regs.get .rsp + 328#64) = s.mem.readSize .q (s.regs.get .rsp) := by
  rw [r.stack, BitVec.sub_add_cancel]
  apply Mem.readN_congr
  intro j fit
  have hit := caller_region_contains_offset _ mem.linkValid j fit
  exact r.frame _ (fun inside => mem.linkFrame _ ⟨hit, inside⟩) (fun inside => mem.linkOutput _ ⟨hit, inside⟩)

private theorem saveAddress (s : Cpu) :
    (regionSlice (openingFrame s) 1088 8).base = s.regs.get .rsp - 16#64 ∧
      (regionSlice (openingFrame s) 1096 8).base = s.regs.get .rsp - 8#64 := by
  constructor
  · change s.regs.get .rsp - 1104#64 + 1088#64 = _
    bv_omega
  · change s.regs.get .rsp - 1104#64 + 1096#64 = _
    bv_omega

private theorem restoreMemory (s : Cpu) (valid : (openingFrame s).Valid) :
    (savedMemory s).readSize .q (s.regs.get .rsp - 16#64) = s.regs.get .rbp ∧
      (savedMemory s).readSize .q (s.regs.get .rsp - 8#64) = s.regs.get .rbx := by
  constructor
  · exact read64_write64 _ _ _
  · refine Eq.trans ?_ (read64_write64 s.mem (s.regs.get .rsp - 8#64) (s.regs.get .rbx))
    apply Mem.readN_congr
    intro j fit
    change j < 8 at fit
    have lo := regionSlice_valid _ 1088 8 valid (by decide : 1088 + 8 ≤ 1104)
    have hi := regionSlice_valid _ 1096 8 valid (by decide : 1096 + 8 ≤ 1104)
    have apart := regionSlices_disjoint _ 1088 8 1096 8 valid (by decide) (by decide : 1096 + 8 ≤ 1104)
    have hit := caller_region_contains_offset _ hi j fit
    have p := caller_outside_delta _ lo _ (fun other => apart _ ⟨other, hit⟩)
    rw [(saveAddress s).1, (saveAddress s).2] at p
    exact store64_outside _ _ _ _ p

private theorem finalSaves {profile base rights s stage value events final}
    (r : FinalReturned profile base rights s stage value events final)
    (valid : (openingFrame s).Valid) :
    final.mem.readSize .q (final.regs.get .rsp + 312#64) = s.regs.get .rbp ∧
      final.mem.readSize .q (final.regs.get .rsp + 320#64) = s.regs.get .rbx := by
  have bp : final.regs.get .rsp + 312#64 = s.regs.get .rsp - 16#64 := by rw [r.stack]; bv_omega
  have bx : final.regs.get .rsp + 320#64 = s.regs.get .rsp - 8#64 := by rw [r.stack]; bv_omega
  have low := (saveAddress s).1
  have high := (saveAddress s).2
  constructor
  · rw [bp]
    refine Eq.trans ?_ (restoreMemory s valid).1
    apply Mem.readN_congr
    intro j small
    rw [← low]
    apply r.saved
    unfold savedExtent
    change (regionSlice (openingFrame s) 1088 16).Contains ((regionSlice (openingFrame s) 1088 16).base + BitVec.ofNat 64 j)
    exact caller_region_contains_offset _ (regionSlice_valid _ _ _ valid (by decide : 1088 + 16 ≤ 1104)) _
      (by change j < 16; change j < 8 at small; omega)
  · rw [bx]
    refine Eq.trans ?_ (restoreMemory s valid).2
    apply Mem.readN_congr
    intro j small
    rw [← high]
    have loc : (regionSlice (openingFrame s) 1096 8).base + BitVec.ofNat 64 j =
        (savedExtent s).base + BitVec.ofNat 64 (8 + j) := by
      change (openingFrame s).base + 1096#64 + BitVec.ofNat 64 j =
        (openingFrame s).base + 1088#64 + BitVec.ofNat 64 (8 + j)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      rw [BitVec.add_assoc (openingFrame s).base 1088#64 8#64, show 1088#64 + 8#64 = 1096#64 by decide]
    rw [loc]
    apply r.saved
    exact caller_region_contains_offset _ (regionSlice_valid _ _ _ valid (by decide : 1088 + 16 ≤ 1104)) _
      (by change 8 + j < 16; change j < 8 at small; omega)


private theorem exitGrants {profile base rights s stage value events final words}
    (c : StreamingMemory profile base rights s words) (mem : ReturnMemory profile base rights s)
    (r : FinalReturned profile base rights s stage value events final) :
    observedDataGrants rights wrapperReturn final := by
  have valid := Crypto.HMACSHA256.stackRegion_valid _ _ c.stackSpace
  have saveRead (addr : Val) (off : Nat) (atSlot : addr = (regionSlice (openingFrame s) off 8).base)
      (fits : off + 8 ≤ 1104) (j : Nat) (fit : j < 8) :
      canonical (addr + BitVec.ofNat 64 j) = true ∧ rights.readable (addr + BitVec.ofNat 64 j) := by
    rw [atSlot]
    exact c.stackRead _ (regionSlice_inside _ off 8 valid fits _
      (caller_region_contains_offset _ (regionSlice_valid _ off 8 valid fits) j fit))
  apply fragmentDataGrants_fromObservations
  · intro i hit u
    simp only [wrapperReturn, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl <;> rfl
  · intro e hit access present p granted
    rw [exitObserved _ r.live, exitEvents] at hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl
    · cases present
    · obtain rfl := List.mem_singleton.mp present
      obtain ⟨j, fit, rfl⟩ := granted
      apply saveRead _ 1088 _ (by decide) j fit
      rw [(saveAddress s).1, r.stack]
      bv_omega
    · obtain rfl := List.mem_singleton.mp present
      obtain ⟨j, fit, rfl⟩ := granted
      apply saveRead _ 1096 _ (by decide) j fit
      rw [(saveAddress s).2, r.stack]
      bv_omega
    · obtain rfl := List.mem_singleton.mp present
      obtain ⟨j, fit, rfl⟩ := granted
      rw [r.stack, BitVec.sub_add_cancel]
      exact mem.linkRead _ (caller_region_contains_offset _ mem.linkValid j fit)

structure Returned (s out : Cpu) (value : Crypto.Reference.SHA512Final.Input) : Prop where
  live : out.ms = none
  pc : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  status : out.regs.get .rax = 0#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  frame : ∀ p, ¬(openingFrame s).Contains p → ¬(outputRegion s).Contains p → out.mem.read p = s.mem.read p
  digest : ∀ i : Fin 64, out.mem.read (s.regs.get .rcx + BitVec.ofNat 64 i.val) =
    (Crypto.Reference.SHA512Final.digestState value).bytes[i.val].toBitVec

set_option maxRecDepth 14000 in
private theorem returned {profile base rights s stage value events final words}
    (c : StreamingMemory profile base rights s words) (mem : ReturnMemory profile base rights s)
    (r : FinalReturned profile base rights s stage value events final) :
    Returned s (run wrapperReturn final) value := by
  have link := originalLink mem r
  have abi := return_effect final r.live ((congrArg (fun p : Val => canonical p = true) link).mpr mem.target)
  have slots := finalSaves r (Crypto.HMACSHA256.stackRegion_valid _ _ c.stackSpace)
  refine ⟨abi.1, abi.2.1.trans link, ?_, (abi.2.2.2.2.2.1 _ (by decide) (by decide) (by decide)).trans r.status,
    ?_, ?_, ?_⟩
  · exact abi.2.2.1.trans ((congrArg (· + 336#64) r.stack).trans (by bv_omega))
  · intro i
    by_cases low : i.val = 0
    · have eq : i = ⟨0, by decide⟩ := Fin.ext low
      rw [eq]
      exact abi.2.2.2.1.trans slots.2
    · by_cases second : i.val = 1
      · have eq : i = ⟨1, by decide⟩ := Fin.ext second
        rw [eq]
        exact abi.2.2.2.2.1.trans slots.1
      · have high : 2 ≤ i.val := by omega
        refine (abi.2.2.2.2.2.1 (savedReg i) ?_ ?_ ?_).trans (r.unspilled i high)
        · clear low second high; revert i; decide +kernel
        · have test : ∀ i : Fin 6, 2 ≤ i.val → savedReg i ≠ .rbx := by decide +kernel
          exact test i high
        · have test : ∀ i : Fin 6, 2 ≤ i.val → savedReg i ≠ .rbp := by decide +kernel
          exact test i high
  · intro p frame out
    rw [abi.2.2.2.2.2.2]
    exact r.frame p frame out
  · intro i
    rw [abi.2.2.2.2.2.2]
    exact r.digest i

set_option maxRecDepth 14000 in
private theorem exitAccess {profile base rights s stage value events final words}
    (c : StreamingMemory profile base rights s words) (mem : ReturnMemory profile base rights s)
    (r : FinalReturned profile base rights s stage value events final) :
    MachineSeedAccess seedDecode (image profile).toList base rights final wrapperReturn := by
  have loadedExit := loaded_kept c.wrapperValid (offset := 0) (BitVec.add_zero _).symm
    (by simp [wrapperRegion]) c.text
    (fun p hit => r.frame p (fun inside => c.stackWrapper p ⟨inside, hit⟩)
      (fun inside => mem.outputWrapper p ⟨inside, hit⟩))
  have pc : final.rip = base + BitVec.ofNat 64 117 := r.pc
  have checked : checkedFragment seedDecode (image profile).toList 117 wrapperReturn = true := by
    cases profile <;> decide +kernel
  exact fragmentPlacement_fromText checked pc loadedExit c.code (exitGrants c mem r) (returned c mem r).live

set_option maxRecDepth 14000 in
theorem close_matched {profile base a b s t stageS stageT x y events finalS finalT words}
    (left : StreamingMemory profile base a s words) (right : StreamingMemory profile base b t words)
    (memS : ReturnMemory profile base a s) (memT : ReturnMemory profile base b t)
    (runS : FinalReturned profile base a s stageS x events finalS)
    (runT : FinalReturned profile base b t stageT y events finalT)
    (sp : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ ev outS outT, Replay profile base a stageS ev outS ∧ Replay profile base b stageT ev outT ∧
      Returned s outS x ∧ Returned t outT y ∧ ev.length ≤ events.length + 4 := by
  have ls := seedReplay_observed (exitAccess left memS runS)
  have lt := seedReplay_observed (exitAccess right memT runT)
  have stack := runS.stack.trans ((congrArg (· - 328#64) sp).trans runT.stack.symm)
  have same : blockObservation wrapperReturn finalS = blockObservation wrapperReturn finalT := by
    rw [exitObserved _ runS.live, exitObserved _ runT.live, runS.pc, runT.pc, stack]
  refine ⟨_, _, _, runS.trace.append (Replay.fromLocal ls),
    runT.trace.append (same.symm ▸ Replay.fromLocal lt),
    returned left memS runS, returned right memT runT, ?_⟩
  rw [List.length_append, ls.event_count]
  exact Nat.le_refl _

end Crypto.Ed25519.Hash.X86_64
