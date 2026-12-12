import Proofs.Ed25519Sign.ARM64HashMemory

namespace Crypto.Ed25519.Sign.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Ed25519.Hash.ARM64 (LinkProfile linkedProgram hashScope ScheduledResult ClosingCall)
open Crypto.HMACSHA256 (stackRegion_valid regionSlice_inside)
open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Block (Word)

structure HashStageInput (slot : HashSlot) (profile : LinkProfile) (base root : Word)
    (scope : BorrowScope) (s : State) where
  pc : s.pc = base + BitVec.ofNat 64 (stageStart slot.stage)
  live : s.status = .Running
  sp : s.sp = root - 576#64
  signText : (program base).CodeLoaded s.mem
  signOwned : ∀ i < 300, scope.protected (base + BitVec.ofNat 64 i)
  stack : HashStack root s.mem
  counts : HashCounts base root s.mem
  link : HashLink profile (base + 880#64) root s.mem
  wrapperValid : (⟨base + 880#64, (linkedProgram profile (base + 880#64)).code.length⟩ : Region).Valid
  message : ByteList
  extent : Nat
  input : HashMessage s.mem (s.readReg64 .x19) root message extent
  prefixBytes : ByteArray
  prefixWidth : prefixBytes.size = 8 * slot.words
  prefixValue : ∀ i : Fin prefixBytes.size,
    s.mem.read8 (s.sp + BitVec.ofNat 64 slot.prefixOffset + BitVec.ofNat 64 i.val) =
      prefixBytes[i.val]!.toBitVec
  footprint : HashFootprint scope profile base root (s.readReg64 .x19) extent

set_option maxHeartbeats 1600000 in
def closingFromActual {slot profile base root scope s}
    (input : HashStageInput slot profile base root scope s) (entry : State)
    (projection : CPUProjection entry = CPUProjection (childEntry slot.stage s))
    (held : SameCellsOn scope.protected s.mem entry.mem) :
    ClosingCall profile (base + 880#64) := by
  have stack := input.stack.transfer (fun p hit => (held p (.inr (input.footprint.stack p hit))).symm)
  have counts := input.counts.transfer (fun k p hit => (held p (input.footprint.count k p hit)).symm)
  have link := input.link.transfer (fun p hit => (held p (input.footprint.wrapper p hit)).symm)
    input.wrapperValid (fun p hit => (held p (input.footprint.sha p hit)).symm)
  have msg := input.input.transfer (fun p hit => (held p (input.footprint.descriptor p hit)).symm)
  refine admit_hash slot profile base root s entry input.pc input.live input.sp projection stack counts link
    input.message input.extent msg input.prefixBytes input.prefixWidth ?_
  intro i
  let p := s.sp + BitVec.ofNat 64 slot.prefixOffset + BitVec.ofNat 64 i.val
  have pfx := (hash_frame slot base root s entry input.pc input.sp projection).2.1
  have arg := (hash_actual_setup slot base s entry input.pc projection).2.2.2.1
  have address : p = entry.readReg64 .x0 + BitVec.ofNat 64 i.val := by
    rw [arg]
  have inside : (Crypto.Ed25519.Hash.ARM64.prefixRegion entry slot.words).Contains p := by
    rw [address]
    refine caller_region_contains_offset (Crypto.Ed25519.Hash.ARM64.prefixRegion entry slot.words) ?_ i.val ?_
    · rw [pfx]
      apply Crypto.HMACSHA256.regionSlice_valid _ _ _ (stackRegion_valid root 1792 stack.space)
      change 1216 + slot.prefixOffset + 8 * slot.words ≤ 1792
      cases slot <;> decide
    · change i.val < 8 * slot.words
      rw [← input.prefixWidth]
      exact i.isLt
  -- The prefix is in the signer's current private local frame.
  have within : (localFrame root).Contains p := by
    rw [pfx] at inside
    exact regionSlice_inside _ _ _ (stackRegion_valid root 1792 stack.space)
      (by change 1216 + slot.prefixOffset + 8 * slot.words ≤ 1792; cases slot <;> decide) p inside
  exact (read8_of_cell p (held p (.inr (input.footprint.stack p within))).symm).trans (input.prefixValue i)

@[simp] theorem closingFields {slot profile base root scope s}
    (input : HashStageInput slot profile base root scope s) (entry : State)
    (projection : CPUProjection entry = CPUProjection (childEntry slot.stage s))
    (held : SameCellsOn scope.protected s.mem entry.mem) :
    let call := closingFromActual input entry projection held
    call.cpu = entry ∧ call.words = slot.words ∧ call.message = input.message ∧
    call.extent = input.extent ∧ call.prefixBytes = input.prefixBytes := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

structure HashStageResult {slot profile base root scope s}
    (input : HashStageInput slot profile base root scope s) (out : State) : Prop where
  live : out.status = .Running
  sp : out.sp = s.sp
  pc : out.pc = base + BitVec.ofNat 64 (stageSite slot.stage + 4)
  digest : ∀ i : Fin 64,
    out.mem.read8 (s.sp + BitVec.ofNat 64 slot.digestOffset + BitVec.ofNat 64 i.val) =
      ((Crypto.Reference.Ed25519HashRFC.reference input.prefixBytes input.message.bytes).2.get i).toBitVec
  saved : ∀ i : Fin 12,
    out.readReg64 (Crypto.HMACSHA256.ARM64.savedRegister i.val) =
      (childEntry slot.stage s).readReg64 (Crypto.HMACSHA256.ARM64.savedRegister i.val)
  x18 : out.readReg64 .x18 = (childEntry slot.stage s).readReg64 .x18
  vectors : out.vregs = (childEntry slot.stage s).vregs
  fpsr : out.fpsr = (childEntry slot.stage s).fpsr
  thread : out.tpidrEl0 = (childEntry slot.stage s).tpidrEl0
  held : ∀ p, scope.protected p →
    ¬(Crypto.Ed25519.Hash.ARM64.openingFrame (childEntry slot.stage s)).Contains p →
    ¬(⟨s.sp + BitVec.ofNat 64 slot.digestOffset, 64⟩ : Region).Contains p →
    out.mem.cells p = s.mem.cells p

private theorem hashStageResult {slot profile base root scope s}
    (input : HashStageInput slot profile base root scope s) (entry : State)
    (projection : CPUProjection entry = CPUProjection (childEntry slot.stage s))
    (held : SameCellsOn scope.protected s.mem entry.mem)
    (out : State)
    (result : ScheduledResult (closingFromActual input entry projection held) out)
    (frame : ∀ p, scope.protected p →
      ¬(hashScope (closingFromActual input entry projection held)).exclusive p →
      out.mem.cells p = entry.mem.cells p) : HashStageResult input out := by
  obtain ⟨_, sp, _, _, _, _, digest⟩ := hash_actual_setup slot base s entry input.pc projection
  have register (r : Reg) : entry.readReg64 r = (childEntry slot.stage s).readReg64 r := by
    simpa only [projection_read64] using congrArg (fun st : State => st.readReg64 r) projection
  have vec := congrArg State.vregs projection
  have fpsrEq := congrArg State.fpsr projection
  have tls := congrArg State.tpidrEl0 projection
  refine ⟨result.abi.live, result.abi.stack.trans sp, ?_, ?_, ?_, result.x18.trans (register _),
    result.vectors.trans vec, result.fpsr.trans fpsrEq,
    result.threadPointer.trans tls, ?_⟩
  · exact result.abi.returnPC.trans ((register _).trans (hash_link_register slot base s input.pc))
  · intro i
    rw [← digest]
    exact result.digest i
  · intro i
    exact (result.abi.saved i).trans (register _)
  · intro p owned outside destination
    apply (frame p owned ?_).trans (held p owned).symm
    intro child
    rcases child with stackHit | outputHit
    · apply outside
      have stackEq := congrArg State.sp projection
      simp only [projection_sp] at stackEq
      change (Crypto.HMACSHA256.stackRegion entry.sp 1088).Contains p at stackHit
      rw [stackEq] at stackHit
      exact stackHit
    · apply destination
      change (⟨entry.readReg64 .x3, 64⟩ : Region).Contains p at outputHit
      rwa [digest] at outputHit

set_option maxHeartbeats 2200000 in
theorem hash_stage_scheduled_pair {slot profile base rootL rootR scopeL scopeR s t}
    (left : HashStageInput slot profile base rootL scopeL s)
    (right : HashStageInput slot profile base rootR scopeR t)
    (sameStack : s.sp = t.sp)
    (messagePointer : s.readReg64 .x19 = t.readReg64 .x19)
    (offset : left.message.offset = right.message.offset)
    (count : left.message.bytes.size = right.message.bytes.size)
    (envL : BorrowEnvironment scopeL (fun _ => True)) (envR : BorrowEnvironment scopeR (fun _ => True))
    (tick : Nat) :
    ∃ outL outR events,
      (∀ fpcr, Schedule envL tick ⟨s, fpcr⟩ events ⟨outL, fpcr⟩) ∧
      (∀ fpcr, Schedule envR tick ⟨t, fpcr⟩ events ⟨outR, fpcr⟩) ∧
      events.length ≤ (stageSetup slot.stage).length + 1 + (18000 * left.message.bytes.size + 1221171) ∧
      HashStageResult left outL ∧ HashStageResult right outR := by
  obtain ⟨entryL, setupL, runL, steps, viewL, heldL, accessL, traceL⟩ :=
    dispatch_scheduled slot.stage left.pc left.live left.signText left.signOwned envL tick
  obtain ⟨entryR, setupR, runR, _, viewR, heldR, accessR, traceR⟩ :=
    dispatch_scheduled slot.stage right.pc right.live right.signText right.signOwned envR tick
  have same : setupL = setupR := by rw [traceL, traceR, sameStack]
  let a := closingFromActual left entryL viewL heldL
  let b := closingFromActual right entryR viewR heldR
  have spL := hash_scope_inside slot a left.pc left.sp left.stack.space viewL rfl left.footprint
  have spR := hash_scope_inside slot b right.pc right.sp right.stack.space viewR rfl right.footprint
  have agreement := hash_stage_public slot left.pc right.pc sameStack messagePointer
    a b viewL viewR rfl rfl offset count
  obtain ⟨outL, outR, child, childL, childR, work, resultL, resultR, frameL, frameR, childAccessL, childAccessR⟩ :=
    scheduled_hash_pair a b agreement spL.1 spR.1 spL.2 spR.2 envL envR (tick + setupL.length)
  have work' : child.length ≤ 18000 * left.message.bytes.size + 1221171 := work
  refine ⟨outL, outR, setupL ++ child, ?_, ?_, ?_,
    hashStageResult left entryL viewL heldL outL resultL frameL,
    hashStageResult right entryR viewR heldR outR resultR frameR⟩
  · intro fpcr
    exact (Schedule.ofLocal runL accessL fpcr).append (Schedule.ofChild (childL fpcr) childAccessL)
  · intro fpcr
    rw [same]
    exact (Schedule.ofLocal runR accessR fpcr).append (Schedule.ofChild (by simpa only [← same] using childR fpcr) (by simpa only [← same] using childAccessR))
  · rw [List.length_append, steps]
    omega

#print axioms closingFromActual
#print axioms hash_stage_scheduled_pair

end Crypto.Ed25519.Sign.ARM64
