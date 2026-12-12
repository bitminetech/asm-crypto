import Proofs.Ed25519Sign.ARM64HashSlots
import Proofs.Ed25519Hash.ARM64Scheduling
import Proofs.Ed25519PublicKey.ARM64LinkedMemoryFrameCore

namespace Crypto.Ed25519.Sign.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Ed25519.Hash.ARM64 (ClosingCall HashPublic hashScope scheduledHash_matched)
open Crypto.SHA512Final.ARM64 (FramedSchedule)
open Crypto.Reference.SHA512Block (Word)

def childEnvironment {parent child : BorrowScope}
    (larger : ∀ p, child.protected p → parent.protected p)
    (exclusive : ∀ p, child.exclusive p → parent.exclusive p)
    (env : BorrowEnvironment parent (fun _ => True)) (tick : Nat) :
    BorrowEnvironment child (fun _ => True) where
  advance step := env.advance (tick + step)
  event step := env.event (tick + step)
  cpu step := env.cpu (tick + step)
  cells step s live p hit := env.cells (tick + step) s live p (larger p hit)
  accesses step s live := by
    have h := env.accesses (tick + step) s live
    exact ⟨fun p hit => h.1 p (exclusive p hit), fun p hit => h.2.1 p (larger p hit),
      fun p hit => h.2.2.1 p (larger p hit), fun p hit => h.2.2.2 p (larger p hit)⟩

theorem liftSchedule {parent child : BorrowScope}
    (inside : ∀ p, child.protected p → parent.protected p)
    (exclusive : ∀ p, child.exclusive p → parent.exclusive p)
    (env : BorrowEnvironment parent (fun _ => True)) (tick : Nat) {step before events after}
    (run : FramedSchedule (childEnvironment inside exclusive env tick) step before events after) :
    FramedSchedule env (tick + step) before events after := by
  induction run with
  | nil => exact .nil _ _
  | step form running decoded fetched globals safe rest ih =>
    exact .step form running decoded fetched globals safe (by simpa only [Nat.add_assoc] using ih)

open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay linkedInstruction)
open Crypto.ChaCha20.ARM64 (execute)

private theorem framedStartsRunning {scope : BorrowScope}
    {env : BorrowEnvironment scope (fun _ => True)} {tick start events exit}
    (run : FramedSchedule env tick start events exit) (running : exit.cpu.status = .Running) :
    start.cpu.status = .Running := by
  cases run with
  | nil => exact running
  | step _ live _ _ _ _ _ =>
    have same := congrArg State.status (env.cpu tick start.cpu)
    exact same.symm.trans live

theorem framedPreservesCell {scope : BorrowScope}
    {env : BorrowEnvironment scope (fun _ => True)} {tick start events exit}
    (run : FramedSchedule env tick start events exit) (running : exit.cpu.status = .Running)
    (p : Word) (held : scope.protected p)
    (untouched : ∀ e ∈ events, ¬(observedAccessEvent e).writes p) :
    exit.cpu.mem.cells p = start.cpu.mem.cells p := by
  induction run with
  | nil => rfl
  | @step tick before _ i image rest form live decoded fetched globals safe tail ih =>
    let ready := env.advance tick before.cpu
    have stepLive : (execute i ready).status = .Running := framedStartsRunning tail running
    have singleton : LinkedReplay ready [instructionObservation i ready] (execute i ready) :=
      .step form live decoded fetched (.nil _ stepLive)
    have localCell := singleton.frame p (fun e member => untouched e
      (List.mem_cons.mpr (.inl (List.mem_singleton.mp member))))
    exact (ih running (fun e member => untouched e (List.mem_cons_of_mem _ member))).trans
      (localCell.trans (env.cells tick before.cpu trivial p held).symm)

theorem scheduled_hash_pair {profile base} (left right : ClosingCall profile base)
    (agreement : HashPublic left right) {scopeL scopeR : BorrowScope}
    (insideL : ∀ p, (hashScope left).protected p → scopeL.protected p)
    (insideR : ∀ p, (hashScope right).protected p → scopeR.protected p)
    (exclusiveL : ∀ p, (hashScope left).exclusive p → scopeL.exclusive p)
    (exclusiveR : ∀ p, (hashScope right).exclusive p → scopeR.exclusive p)
    (envL : BorrowEnvironment scopeL (fun _ => True))
    (envR : BorrowEnvironment scopeR (fun _ => True)) (tick : Nat) :
    ∃ endL endR events,
      (∀ fpcr, FramedSchedule envL tick ⟨left.cpu, fpcr⟩ events ⟨endL, fpcr⟩) ∧
      (∀ fpcr, FramedSchedule envR tick ⟨right.cpu, fpcr⟩ events ⟨endR, fpcr⟩) ∧
      events.length ≤ 18000 * left.message.bytes.size + 1221171 ∧
      Crypto.Ed25519.Hash.ARM64.ScheduledResult left endL ∧
      Crypto.Ed25519.Hash.ARM64.ScheduledResult right endR ∧
      (∀ p, scopeL.protected p → ¬(hashScope left).exclusive p → endL.mem.cells p = left.cpu.mem.cells p) ∧
      (∀ p, scopeR.protected p → ¬(hashScope right).exclusive p → endR.mem.cells p = right.cpu.mem.cells p) ∧
      (∀ e ∈ events, CallAccess scopeL (observedAccessEvent e)) ∧
      (∀ e ∈ events, CallAccess scopeR (observedAccessEvent e)) := by
  obtain ⟨endL, endR, events, runL, runR, work, valueL, valueR, accessL, accessR⟩ := scheduledHash_matched
    left right agreement (childEnvironment insideL exclusiveL envL tick) (childEnvironment insideR exclusiveR envR tick)
  have liftedL (fpcr : BitVec 32) : FramedSchedule envL tick ⟨left.cpu, fpcr⟩ events ⟨endL, fpcr⟩ := by
    simpa only [Nat.add_zero] using liftSchedule insideL exclusiveL envL tick (runL fpcr)
  have liftedR (fpcr : BitVec 32) : FramedSchedule envR tick ⟨right.cpu, fpcr⟩ events ⟨endR, fpcr⟩ := by
    simpa only [Nat.add_zero] using liftSchedule insideR exclusiveR envR tick (runR fpcr)
  refine ⟨endL, endR, events, liftedL, liftedR, work, valueL, valueR, ?_, ?_, ?_, ?_⟩
  · intro p held outside
    exact framedPreservesCell (liftedL 0) valueL.abi.live p held
      (fun e reached write => outside ((accessL e reached).2.1 p write))
  · intro p held outside
    exact framedPreservesCell (liftedR 0) valueR.abi.live p held
      (fun e reached write => outside ((accessR e reached).2.1 p write))
  · intro e member
    obtain ⟨reads, writes, releases, protections⟩ := accessL e member
    exact ⟨fun p h => insideL p (reads p h), fun p h => exclusiveL p (writes p h), releases, protections⟩
  · intro e member
    obtain ⟨reads, writes, releases, protections⟩ := accessR e member
    exact ⟨fun p h => insideR p (reads p h), fun p h => exclusiveR p (writes p h), releases, protections⟩

theorem hash_stage_public (slot : HashSlot) {profile base} {s t : State}
    (pcS : s.pc = base + BitVec.ofNat 64 (stageStart slot.stage))
    (pcT : t.pc = base + BitVec.ofNat 64 (stageStart slot.stage))
    (sameSP : s.sp = t.sp)
    (messagePointer : s.readReg64 .x19 = t.readReg64 .x19)
    (left right : ClosingCall profile (base + 880#64))
    (cpuS : CPUProjection left.cpu = CPUProjection (childEntry slot.stage s))
    (cpuT : CPUProjection right.cpu = CPUProjection (childEntry slot.stage t))
    (wordsS : left.words = slot.words) (wordsT : right.words = slot.words)
    (offset : left.message.offset = right.message.offset)
    (count : left.message.bytes.size = right.message.bytes.size) :
    HashPublic left right := by
  obtain ⟨_, leftSP, _, leftPrefix, leftCount, leftMessage, leftDigest⟩ := hash_actual_setup slot base s left.cpu pcS cpuS
  obtain ⟨_, rightSP, _, rightPrefix, rightCount, rightMessage, rightDigest⟩ := hash_actual_setup slot base t right.cpu pcT cpuT
  refine ⟨⟨?_, ?_, ?_, ?_, wordsS.trans wordsT.symm, offset, count⟩, ?_, ?_⟩
  · rw [leftSP, rightSP, sameSP]
  · rw [leftPrefix, rightPrefix, sameSP]
  · rw [leftCount, rightCount]
  · rw [leftMessage, rightMessage, messagePointer]
  · rw [leftDigest, rightDigest, sameSP]
  · have linkL := congrArg (fun st : State => st.readReg64 .lr) cpuS
    have linkR := congrArg (fun st : State => st.readReg64 .lr) cpuT
    simp only [projection_read64] at linkL linkR
    rw [linkL, linkR, hash_link_register slot base s pcS, hash_link_register slot base t pcT]

open Crypto.Ed25519.Hash.ARM64 (LinkProfile prefixRegion countRegion openingFrame linkedProgram shaRegion)
open Crypto.HMACSHA256 (regionSlice_inside stackRegion_valid)

structure HashFootprint (scope : BorrowScope) (profile : LinkProfile) (base root message : Word) (extent : Nat) :
    Prop where
  stack : ∀ p, (localFrame root).Contains p → scope.exclusive p
  count : ∀ slot p, (hashCount base slot).Contains p → scope.protected p
  descriptor : ∀ p, (⟨message, extent⟩ : Region).Contains p → scope.protected p
  wrapper : ∀ p, (⟨base + 880#64, (linkedProgram profile (base + 880#64)).code.length⟩ : Region).Contains p →
    scope.protected p
  sha : ∀ p, (shaRegion profile (base + 880#64)).Contains p → scope.protected p

theorem hash_scope_inside (slot : HashSlot) {profile base root s} {scope : BorrowScope}
    (c : ClosingCall profile (base + 880#64))
    (pc : s.pc = base + BitVec.ofNat 64 (stageStart slot.stage))
    (sp : s.sp = root - 576#64) (space : 1792 ≤ root.toNat)
    (projection : CPUProjection c.cpu = CPUProjection (childEntry slot.stage s))
    (words : c.words = slot.words)
    (footprint : HashFootprint scope profile base root (s.readReg64 .x19) c.extent) :
    (∀ p, (hashScope c).protected p → scope.protected p) ∧
    (∀ p, (hashScope c).exclusive p → scope.exclusive p) := by
  obtain ⟨_, _, _, _, lengthArg, messageArg, _⟩ := hash_actual_setup slot base s c.cpu pc projection
  obtain ⟨frame, prefixEq, digest⟩ := hash_frame slot base root s c.cpu pc sp projection
  have valid := stackRegion_valid root 1792 space
  have exclusive : ∀ p, (hashScope c).exclusive p → scope.exclusive p := by
    intro p hit
    rcases hit with frameHit | digestHit
    · rw [frame] at frameHit
      exact footprint.stack p (regionSlice_inside _ _ _ valid (by change 128 + 1088 ≤ 1792; decide) p frameHit)
    · rw [digest] at digestHit
      apply footprint.stack p
      exact regionSlice_inside _ _ _ valid (by change 1216 + slot.digestOffset + 64 ≤ 1792; cases slot <;> decide)
        p digestHit
  refine ⟨?_, exclusive⟩
  intro p hit
  rcases hit with shared | own
  · rcases shared with prefixHit | countHit | descriptorHit | wrapperHit | shaHit
    · rw [words, prefixEq] at prefixHit
      apply Or.inr (footprint.stack p _)
      exact regionSlice_inside _ _ _ valid
        (by change 1216 + slot.prefixOffset + 8 * slot.words ≤ 1792; cases slot <;> decide) p prefixHit
    · change (⟨c.cpu.readReg64 .x1, 8⟩ : Region).Contains p at countHit
      rw [lengthArg] at countHit
      exact footprint.count slot p countHit
    · rw [messageArg] at descriptorHit
      exact footprint.descriptor p descriptorHit
    · exact footprint.wrapper p wrapperHit
    · exact footprint.sha p shaHit
  · exact Or.inr (exclusive p own)

#print axioms scheduled_hash_pair
#print axioms hash_stage_public
#print axioms hash_scope_inside

end Crypto.Ed25519.Sign.ARM64
