import Proofs.Ed25519PublicKey.ARM64QualifiedScope
import Proofs.Ed25519Expand.ARM64Equal

namespace Crypto.Ed25519.PublicKey.ARM64.Qualified

open Arm64 Crypto.Baseline Crypto.ARM64.Imported

abbrev expandMemory (profile : Expand.ARM64.LinkProfile) (base : Word) (s : State) :=
  Expand.ARM64.memory profile (expandBase base) s

abbrev expandView (profile : Expand.ARM64.LinkProfile) (base : Word) (s : State) :=
  Crypto.SHA512OneShot.memoryView (expandMemory profile base s).policy s.mem

def expandInvocation {profile base s entered} (layout : Layout profile base s)
    (bound : ExpandEntryABI base s entered) (seed : Vector UInt8 32)
    (seedBytes : ∀ i : Fin 32, entered.mem.read8 (s.readReg64 .x0 + BitVec.ofNat 64 i.val) =
      seed[i.val].toBitVec)
    (perms : ∀ p, (scope profile base s).protected p → entered.mem.perm p = s.mem.perm p)
    (lazy : ∀ p, (scope profile base s).shared p ∨ (frame s).Contains p →
      entered.mem.isLazyFree p = s.mem.isLazyFree p)
    (code : (Expand.ARM64.expandProgram profile (expandBase base)).CodeLoaded
      (expandView profile base entered))
    (sha : Crypto.SHA512Blocks.ARM64.Caller.LinkedImage
      (Expand.ARM64.shaBase profile (expandBase base)) (expandView profile base entered)) :
    Expand.ARM64.Invocation (expandBase base) profile := by
  have lower : (288#64 : Word).toNat ≤ s.sp.toNat :=
    Nat.le_trans (by decide : 288 ≤ 1504) layout.enough
  have sp : entered.sp.toNat = s.sp.toNat - 288 := by
    rw [bound.sp, BitVec.toNat_sub_of_le lower]
    rfl
  have align (n : Nat) (ordered : n ≤ s.sp.toNat) (multiple : n % 16 = 0) :
      (s.sp.toNat - n) % 16 = 0 := by
    have start := layout.stackAligned
    omega
  refine ⟨entered, seed, ?_, ?_, ?_, bound.pc, bound.alive, expandLayout layout bound,
    expandGrants layout bound perms lazy, ?_, code, sha⟩
  · rw [sp]
    have := layout.enough
    omega
  · rw [sp]
    exact align 288 lower (by decide)
  · rw [bound.expanded, BitVec.toNat_sub_of_le lower]
    change (s.sp.toNat - 288) % 8 = 0
    have h := align 288 lower (by decide)
    omega
  · intro i
    rw [bound.seed]
    exact seedBytes i

open Crypto.SHA512Final.ARM64 (FramedSchedule MachineState)

private theorem shiftFrame {child parent : BorrowScope}
    (inside : PointEncode.ARM64.IncludedScope child parent)
    (env : BorrowEnvironment parent (fun _ => True)) (offset : Nat) {tick : Nat}
    {s out : MachineState} {events}
    (run : FramedSchedule (inside.environment env offset) tick s events out) :
    FramedSchedule env (offset + tick) s events out := by
  induction run with
  | nil => exact .nil _ _
  | step form live fetch loaded globals safe tail ih =>
    exact .step form live fetch loaded globals safe (by simpa only [Nat.add_assoc] using ih)

def expandScope {profile base s entered} (layout : Layout profile base s)
    (bound : ExpandEntryABI base s entered) (call : Expand.ARM64.Invocation (expandBase base) profile)
    (original : call.cpu = entered) :
    PointEncode.ARM64.IncludedScope call.memory.scope (scope profile base s) := by
  change PointEncode.ARM64.IncludedScope (expandMemory profile base call.cpu).scope (scope profile base s)
  rw [original]
  exact expandIncluded layout bound

theorem expandStage {profile base s entered} (layout : Layout profile base s)
    (bound : ExpandEntryABI base s entered) (call : Expand.ARM64.Invocation (expandBase base) profile)
    (original : call.cpu = entered) (env : BorrowEnvironment (scope profile base s) (fun _ => True))
    (tick : Nat) :
    ∃ out events,
      (∀ fpcr, FramedSchedule env tick ⟨call.cpu, fpcr⟩ events ⟨out, fpcr⟩) ∧
      events.length ≤ 35393 ∧ Expand.ARM64.NativeResult call out ∧
      (∀ event ∈ events, CallAccess call.memory.scope (observedAccessEvent event)) ∧
      ∀ event ∈ events, CallAccess (scope profile base s) (observedAccessEvent event) := by
  let inside := expandScope layout bound call original
  let childEnv := inside.environment env tick
  have complete : (Expand.ARM64.specification profile).Complete :=
    (Expand.ARM64.ed25519_expand.equal profile).referenceAndSafety
  obtain ⟨out, events, run, count, result, accesses⟩ := complete call childEnv
  exact ⟨out, events, fun fpcr => by simpa only [Nat.add_zero] using shiftFrame inside env tick (run fpcr),
    count, result, (fun event seen => accesses event seen _ (by simp [Expand.ARM64.specification])),
    fun event seen => inside.access (accesses event seen _ (by simp [Expand.ARM64.specification]))⟩

theorem expandPaired {profile base s t enteredA enteredB}
    (layoutA : Layout profile base s) (layoutB : Layout profile base t)
    (boundA : ExpandEntryABI base s enteredA) (boundB : ExpandEntryABI base t enteredB)
    (a b : Expand.ARM64.Invocation (expandBase base) profile)
    (originalA : a.cpu = enteredA) (originalB : b.cpu = enteredB)
    (stack : s.sp = t.sp) (input : s.readReg64 .x0 = t.readReg64 .x0)
    (envA : BorrowEnvironment (scope profile base s) (fun _ => True))
    (envB : BorrowEnvironment (scope profile base t) (fun _ => True)) (tick : Nat) :
    ∃ outA outB events, events.length ≤ 35393 ∧
      (∀ fpcr, FramedSchedule envA tick ⟨a.cpu, fpcr⟩ events ⟨outA, fpcr⟩) ∧
      (∀ fpcr, FramedSchedule envB tick ⟨b.cpu, fpcr⟩ events ⟨outB, fpcr⟩) ∧
      Expand.ARM64.NativeResult a outA ∧ Expand.ARM64.NativeResult b outB ∧
      (∀ event ∈ events, CallAccess a.memory.scope (observedAccessEvent event)) ∧
      (∀ event ∈ events, CallAccess b.memory.scope (observedAccessEvent event)) := by
  let insideA := expandScope layoutA boundA a originalA
  let insideB := expandScope layoutB boundB b originalB
  have agrees : a.PubliclyAgrees b := by
    constructor
    · rw [originalA, originalB, boundA.sp, boundB.sp, stack]
    · rw [originalA, originalB, boundA.seed, boundB.seed, input]
    · rw [originalA, originalB, boundA.expanded, boundB.expanded, stack]
    · rw [originalA, originalB, boundA.link, boundB.link]
  obtain ⟨events, _, _, serialA, serialB, resultA, resultB, count⟩ :=
    Expand.ARM64.expand_matched a.matchedEntry b.matchedEntry agrees.stack agrees.input agrees.output agrees.link
  obtain ⟨outA, runA, valueA⟩ := Expand.ARM64.lift_native a (insideA.environment envA tick) serialA resultA
  obtain ⟨outB, runB, valueB⟩ := Expand.ARM64.lift_native b (insideB.environment envB tick) serialB resultB
  exact ⟨outA, outB, events, count,
    fun fpcr => by simpa only [Nat.add_zero] using shiftFrame insideA envA tick (runA fpcr),
    fun fpcr => by simpa only [Nat.add_zero] using shiftFrame insideB envB tick (runB fpcr),
    valueA, valueB, serialA.borrowed_accesses (a.memory.scoped a.layout a.cpu.mem),
    serialB.borrowed_accesses (b.memory.scoped b.layout b.cpu.mem)⟩

end Crypto.Ed25519.PublicKey.ARM64.Qualified
