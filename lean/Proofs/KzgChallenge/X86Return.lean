import Proofs.KzgChallenge.X86AfterHash

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Crypto.Kzg.Challenge.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64 (Event platformState savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (HmacRoutine frame_epilogue_ready routineAddress returnCode restoredState
  restored_stack_and_link restored_register restored_live frame_saved_word savedBase savedOffset)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)

def savedRegion (s : Cpu) : Region := ⟨savedBase s, 48⟩

private theorem saved_slice (s : Cpu) : savedRegion s = regionSlice (ownedStack s) 520 48 := by
  have p : savedBase s = (ownedStack s).base + BitVec.ofNat 64 520 := by
    change s.regs.get .rsp - 48#64 = s.regs.get .rsp - 568#64 + BitVec.ofNat 64 520
    bv_omega
  exact congrArg (fun a : Val => (⟨a, 48⟩ : Region)) p

private theorem nested_slice (s : Cpu) : nestedStack s = regionSlice (ownedStack s) 0 512 := by
  unfold nestedStack regionSlice ownedStack
  simp

private theorem saved_rights {image : Image} {base : Val} (c : Invocation image base)
    (j : Nat) (inside : j < 56) :
    canonical (savedBase c.cpu + BitVec.ofNat 64 j) = true ∧
      c.authority.readable (savedBase c.cpu + BitVec.ofNat 64 j) := by
  let p := savedBase c.cpu + BitVec.ofNat 64 j
  have frameMember : ownedStack c.cpu ∈ exclusiveRegions c.cpu := by simp [exclusiveRegions]
  have sharedMember : linkage c.cpu ∈ sharedRegions image base c.cpu := by simp [sharedRegions]
  have frame := c.valid _ (List.mem_append_right _ frameMember)
  have ret := c.valid _ (List.mem_append_left _ sharedMember)
  have property : (scope image base c.cpu).protected p := by
    by_cases inSaves : j < 48
    ·
      have valid := regionSlice_valid (ownedStack c.cpu) 520 48 frame (by change _ ≤ 568; decide)
      have cell : (savedRegion c.cpu).Contains p := by
        have savedValid : (savedRegion c.cpu).Valid := saved_slice c.cpu ▸ valid
        exact caller_region_contains_offset _ savedValid _ inSaves
      exact .inr ⟨_, frameMember, regionSlice_inside _ _ _ frame
        (by change _ ≤ 568; decide) p (saved_slice c.cpu ▸ cell)⟩
    · have addr : p = (linkage c.cpu).base + BitVec.ofNat 64 (j - 48) := by
        change c.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 j =
          c.cpu.regs.get .rsp + BitVec.ofNat 64 (j - 48)
        have h : j = 48 + (j - 48) := by omega
        conv_lhs => rw [h, BitVec.ofNat_add, ← BitVec.add_assoc]
        rw [show BitVec.ofNat 64 48 = 48#64 from rfl, BitVec.sub_add_cancel]
      rw [addr]
      exact .inl ⟨_, sharedMember, caller_region_contains_offset _ ret _ (by change _ < 8; omega)⟩
  exact ⟨c.canonicalData _ property, c.readable _ property⟩

theorem restore_ready {image : Image} {base : Val} {a : Authority} (original s : Cpu)
    (text : Crypto.X86_64.Linked.CodeAuthority (chunks image) base a)
    (read : ∀ j < 56, canonical (savedBase original + BitVec.ofNat 64 j) = true ∧
      a.readable (savedBase original + BitVec.ofNat 64 j))
    (pc : s.rip = base + 169#64) (stack : s.regs.get .rsp = original.regs.get .rsp - 56#64)
    (live : s.ms = none) (df : s.flags.df = false) :
    Ready a s (decodedFragment .exit) := by
  let label := HmacRoutine.key.image
  let p := base + 101#64
  let modelBase := p - BitVec.ofInt 64 label.offset
  have address : routineAddress modelBase label = p := by unfold routineAddress modelBase; rw [BitVec.sub_add_cancel]
  have region : ∀ j < label.image.size, 101 + j < byteLength (chunks image) := by
    have h : 101 + label.image.size ≤ byteLength (chunks image) := by cases image <;> decide +kernel
    exact fun j hj => by omega
  rw [return_decoded]
  have returnPC : s.rip = routineAddress modelBase label + 68#64 := by
    rw [address, pc]
    change base + 169#64 = base + 101#64 + 68#64
    rw [BitVec.add_assoc]
    rfl
  refine ready_of_hmac_range (frame_epilogue_ready .key modelBase a s returnPC live df ?_ ?_)
  · intro i hi
    change canonical (routineAddress modelBase label + BitVec.ofNat 64 i) = true ∧ _
    rw [address]
    change canonical (base + 101#64 + BitVec.ofNat 64 i) = true ∧ _
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 101 = 101#64 from rfl, ← BitVec.ofNat_add]
    exact text.code (101 + i) (region i hi)
  · intro j hj
    have rel : s.regs.get .rsp + 8#64 = savedBase original := by rw [stack]; change _ = original.regs.get .rsp - 48#64; bv_omega
    change canonical (s.regs.get .rsp + 8#64 + BitVec.ofNat 64 j) = true ∧ a.readable (s.regs.get .rsp + 8#64 + BitVec.ofNat 64 j)
    rw [rel]
    exact read j hj

private theorem return_ready {image : Image} {base : Val} (c : Invocation image base) (s : Cpu)
    (pc : s.rip = base + 169#64) (stack : s.regs.get .rsp = c.cpu.regs.get .rsp - 56#64)
    (live : s.ms = none) (df : s.flags.df = false) :
    Ready c.authority s (decodedFragment .exit) :=
  restore_ready c.cpu s c.wrapper_authority (saved_rights c) pc stack live df

-- XMM registers are volatile under the core System V ABI. The scalar
-- program additionally preserves their entire modeled contents.
def profilePlatform (i : Image) (s : Cpu) :=
  (Crypto.X86_64.SHA.stablePlatform s, if i.accelerated then none else some s.xmm)

theorem profile_platform {a b : Cpu} (i : Image) (h : platformState a = platformState b) :
    profilePlatform i a = profilePlatform i b := by
  have vectors : a.xmm = b.xmm := congrArg (fun p => p.2.2.1) h
  unfold profilePlatform
  rw [stable_of_platform h, vectors]

theorem HashRun.profile {i : Image} {base : Val} {c : Invocation i base} {a b : Cpu} {l : List Event}
    (u : HashRun c a b l) : profilePlatform i b = profilePlatform i a := by
  cases u with
  | scalar _ ran => exact profile_platform i ran.platform
  | sha fast ran => simp only [profilePlatform, fast, if_true, ran.platform]

structure Result {image : Image} {base : Val} (c : FullInvocation image base) (out : Cpu) : Prop where
  success : out.regs.get .rax = 0
  value : toLE 32 (readLimbs out.mem (resultRegion c.cpu).base).value = referenceBytes c.blob c.commitment
  returned : out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : profilePlatform image out = profilePlatform image c.cpu
  frame : ∀ p, (scope image base c.cpu).protected p → ¬(scope image base c.cpu).exclusive p →
    out.mem.read p = c.cpu.mem.read p

def skipShort : List Instr := [⟨.jmp (.rel 5#64), 2⟩]

def afterJump (s : Cpu) : Cpu := {s with rip := s.rip + 7#64}

def releaseEvents (s : Cpu) : List Event :=
  Crypto.HMACSHA256.X86_64.rangeEvents skipShort s ++
    Crypto.HMACSHA256.X86_64.rangeEvents (decodedFragment .exit) (afterJump s)

private theorem jump_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 7#64) = true) :
    X86.run skipShort s = afterJump s := by
  simp [skipShort, afterJump, X86.run, X86.step, Cpu.stopped, live, Cpu.setRipChecked, Cpu.setRip,
    BitVec.add_assoc, show (2#64 + 5#64) = 7#64 from rfl, target]

structure Finish {image : Image} {base : Val} (c : FullInvocation image base)
    (before out : Cpu) (trace : List Event) : Prop where
  path : LinkedReplay (family image base) c.authority before trace out
  shape : trace = releaseEvents before
  count : trace.length = 9
  result : Result c out

set_option maxHeartbeats 1400000 in
private theorem release_replay {image : Image} {base : Val} (original : Invocation image base)
    (before : Cpu) (pc : before.rip = base + 162#64)
    (stack : before.regs.get .rsp = original.cpu.regs.get .rsp - 56#64)
    (live : before.ms = none) (df : before.flags.df = false)
    (can : canonical (before.mem.readSize .q (before.regs.get .rsp + 56#64)) = true)
    (loaded : Crypto.X86_64.FieldReplay.loaded (chunks image) base before) :
    ∃ events, LinkedReplay (family image base) original.authority before events
      (restoredState before 8#64 4) ∧ events = releaseEvents before ∧ events.length = 9 := by
  have target : before.rip + 7#64 = base + 169#64 := by
    rw [pc, BitVec.add_assoc]
    rfl
  have canonicalTarget : canonical (before.rip + 7#64) = true := by
    rw [target]
    exact (original.wrapper_authority.code 169 (by cases image <;> decide +kernel)).1
  have jumps : Ready original.authority before skipShort := by
    refine ⟨live, ⟨[], rfl, code_byte original (off := 162) (len := 2) pc
      (by cases image <;> decide +kernel), by simp⟩, trivial⟩
  obtain ⟨branch, branchRun, branchCount, branchShape⟩ := replay_sequence
    (checked_capacity_paths image).2.1 pc original.wrapper_authority loaded jumps
  change LinkedReplay _ _ _ _ (X86.run skipShort before) at branchRun
  rw [jump_effect before live canonicalTarget] at branchRun
  have afterPC : (afterJump before).rip = base + 169#64 := target
  obtain ⟨events, exitRun, count, shape⟩ := replay_sequence (checked_fragment image .exit) afterPC
    original.wrapper_authority (branchRun.keeps_code original.wrapper_authority loaded)
    (return_ready original (afterJump before) afterPC stack live df)
  rw [exit_run (afterJump before) live can] at exitRun
  have jumpIrrelevant : restoredState (afterJump before) 8#64 4 = restoredState before 8#64 4 := by
    simp only [restoredState, Crypto.HMACSHA256.X86_64.readyReturn, Crypto.HMACSHA256.X86_64.returnSlots, List.foldl_cons, List.foldl_nil, Crypto.HMACSHA256.X86_64.restoreSlot, Crypto.HMACSHA256.X86_64.releaseFrame, afterJump]
  rw [jumpIrrelevant] at exitRun
  have run : LinkedReplay (family image base) original.authority before (branch ++ events)
      (restoredState before 8#64 4) := branchRun.append exitRun
  have returnedShape : branch ++ events = releaseEvents before := by
    rw [branchShape, shape]
    rfl
  have returnedCount : (branch ++ events).length = 9 := by
    rw [List.length_append, branchCount, count]
    decide +kernel
  exact ⟨_, run, returnedShape, returnedCount⟩

set_option maxHeartbeats 2200000 in
theorem finish {image : Image} {base : Val} {c : FullInvocation image base}
    {head sha edge body : List Event} {ready shaEntry hashed before : Cpu}
    {h : HashPath c.toInvocation head sha ready shaEntry hashed}
    {call : Digest.ChildInvocation (callTarget image base false)}
    (d : DigestPath c h call edge body before) :
    ∃ out events, Finish c before out events := by
  let original := c.toInvocation
  have priorFrame := h.frame
  have platform : profilePlatform image before = profilePlatform image c.cpu := by
    rw [d.outputState]
    exact (profile_platform image d.native.result.platform).trans ((profile_platform image d.linked.keeps_platform).trans
      (h.hashRun.profile.trans (profile_platform image h.entry.keeps_platform)))
  have df : before.flags.df = false :=
    (congrArg (fun x => x.1.2.2.2.2) platform).trans c.direction
  have currentShared (p : Val) (seen : (scope image base c.cpu).shared p) : before.mem.read p = c.cpu.mem.read p := by
    obtain ⟨r, member, present⟩ := seen
    have w : workRegion c.cpu ∈ exclusiveRegions c.cpu := by simp [exclusiveRegions]
    have f : ownedStack c.cpu ∈ exclusiveRegions c.cpu := by simp [exclusiveRegions]
    have o : resultRegion c.cpu ∈ exclusiveRegions c.cpu := by simp [exclusiveRegions]
    have noWork : ¬(workRegion c.cpu).Contains p := fun hit => c.borrow _ w _ member p ⟨hit, present⟩
    have noStack : ¬(ownedStack c.cpu).Contains p := fun hit => c.borrow _ f _ member p ⟨hit, present⟩
    have noOut : ¬(resultRegion c.cpu).Contains p := fun hit => c.borrow _ o _ member p ⟨hit, present⟩
    have valid := c.valid _ (List.mem_append_right _ f)
    exact (d.frame p noWork (fun hit => noStack (regionSlice_inside _ _ _ valid (by change _ ≤ 568; decide) p
      (nested_slice c.cpu ▸ hit))) noOut).trans (framed_frame original p noStack)
  have loaded : Crypto.X86_64.FieldReplay.loaded (chunks image) base before := by
    intro i within
    let region := codeRegion image base
    have m : region ∈ sharedRegions image base c.cpu := by simp [region, sharedRegions]
    have hp := caller_region_contains_offset region (c.valid _ (List.mem_append_left _ m)) i within
    exact (congrArg UInt8.ofBitVec (currentShared _ ⟨_, m, hp⟩)).trans (c.loaded i within)
  have linkageMem : before.mem.readSize .q (c.cpu.regs.get .rsp) = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) := by
    apply word_frame
    intro i hi
    have m : linkage c.cpu ∈ sharedRegions image base c.cpu := by simp [sharedRegions]
    have valid := c.valid _ (List.mem_append_left _ m)
    exact currentShared _ ⟨_, m, caller_region_contains_offset (linkage c.cpu) valid i hi⟩
  have restoreTarget : before.regs.get .rsp + 56#64 = c.cpu.regs.get .rsp := by rw [d.stack, BitVec.sub_add_cancel]
  have can : canonical (before.mem.readSize .q (before.regs.get .rsp + 56#64)) = true := by
    rw [restoreTarget, linkageMem]
    exact c.returnCanonical
  obtain ⟨events, run, returnedShape, returnedCount⟩ :=
    release_replay original before d.returned d.stack d.live df can loaded
  have status : before.regs.get .rax = 0 := by
    rw [d.outputState]
    exact d.native.result.status
  let out := restoredState before 8#64 4
  obtain ⟨sp, rip, memory⟩ := restored_stack_and_link before 8#64 4
  have frameEq : before.regs.get .rsp + 8#64 = savedBase c.cpu := by rw [d.stack]; change _ = c.cpu.regs.get .rsp - 48#64; bv_omega
  have restoredSP : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 := by
    rw [sp, d.stack]
    bv_omega
  have restoredPC : out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) := by
    rw [rip, frameEq]
    change before.mem.readSize .q (c.cpu.regs.get .rsp - 48#64 + 48#64) = _
    rw [BitVec.sub_add_cancel, linkageMem]
  have saved (i : Fin 6) : out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i) := by
    rw [restored_register, frameEq]
    have same : before.mem.readSize .q (savedBase c.cpu + BitVec.ofNat 64 (savedOffset i)) =
        (framed c.cpu).mem.readSize .q (savedBase c.cpu + BitVec.ofNat 64 (savedOffset i)) := by
      apply word_frame
      intro j hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      let p := savedBase c.cpu + BitVec.ofNat 64 (savedOffset i + j)
      have f : ownedStack c.cpu ∈ exclusiveRegions c.cpu := by simp [exclusiveRegions]
      have valid := c.valid _ (List.mem_append_right _ f)
      have inside : (savedRegion c.cpu).Contains p := by
        have v : (savedRegion c.cpu).Valid := saved_slice c.cpu ▸ regionSlice_valid _ _ _ valid (by change _ ≤ 568; decide)
        exact caller_region_contains_offset _ v _ (by change savedOffset i + j < 48; unfold savedOffset; have := i.isLt; omega)
      have cell := regionSlice_inside _ _ _ valid (by change _ ≤ 568; decide) p (saved_slice c.cpu ▸ inside)
      have noHash : ¬(nestedStack c.cpu).Contains p := fun hit =>
        regionSlices_disjoint _ _ _ _ _ valid (by decide) (by change _ ≤ 568; decide) p
          ⟨nested_slice c.cpu ▸ hit, saved_slice c.cpu ▸ inside⟩
      exact d.frame p (fun hit => c.stackWork p ⟨cell, hit⟩) noHash (fun hit => c.stackResult p ⟨cell, hit⟩)
    exact same.trans (frame_saved_word .key c.cpu i)
  have numeric : toLE 32 (readLimbs out.mem (resultRegion c.cpu).base).value = referenceBytes c.blob c.commitment := by
    rw [memory]
    exact d.value
  exact ⟨out, _, run, returnedShape, returnedCount,
    (Crypto.HMACSHA256.X86_64.restored_status before 8#64 4).trans status, numeric, restoredPC, restoredSP,
    (restored_live _ _ _).trans d.live, saved, (profile_platform image run.keeps_platform).trans platform,
    fun p protects exclusive => (congrArg (fun m => m.read p) memory).trans
      (currentShared p (protects.elim id fun h => (exclusive h).elim))⟩

end Crypto.Kzg.Challenge.X86_64
