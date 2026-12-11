import Proofs.Ed25519PointMul.X86Start

namespace Crypto.Ed25519.PointMul.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Ed25519.PointAdd.X86_64 (pointAt)
open Crypto.Ed25519.PointEncode (WellFormed)
open Crypto.X86_64 (Event)

set_option maxRecDepth 8192

structure LoopBoundary {base : Val} (c : Call base) (s : Cpu) (remaining : Nat) : Prop where
  pc : s.rip = if remaining = 0 then base + 468#64 else base + 363#64
  sp : s.regs.get .rsp = c.cpu.regs.get .rsp - 440#64
  live : s.ms = none
  idx : 0 < remaining → s.regs.get .r12 = BitVec.ofNat 64 (remaining - 1)
  scalar : s.regs.get .rbp = (scalarRegion c.cpu).base
  dest : s.regs.get .rbx = (outputRegion c.cpu).base

inductive LoopTrace {base : Val} (c : Call base) : Nat → Cpu → Cpu → List Event → Prop where
  | done (s : Cpu) : LoopTrace c 0 s s []
  | step {n : Nat} {s m t : Cpu} {first rest : List Event} (i : Fin 256) (index : i.val = n)
      (round : RoundTrace c s m i first) (tail : LoopTrace c n m t rest) :
      LoopTrace c (n+1) s t (first ++ rest)

theorem scalarPreserved {base : Val} (c : Call base) {s t : Cpu} {events : List Event}
    (path : NativePath base c.borrowed s events t) :
    scalarAt t (scalarRegion c.cpu).base = scalarAt s (scalarRegion c.cpu).base := by
  apply scalarAt_congr c.scalarFits rfl
  intro p hp
  exact path.keepsNonWritable p (c.sharedNotWritable (.inr (.inr (.inr (.inl hp)))))

private theorem decrement (i : Fin 256) (positive : 0 < i.val) :
    (BitVec.ofNat 64 i.val - 1#64) &&& Size.d.mask = BitVec.ofNat 64 (i.val - 1) :=
  (show ∀ j : Fin 256, 0 < j.val →
    (BitVec.ofNat 64 j.val - 1#64) &&& Size.d.mask = BitVec.ofNat 64 (j.val - 1)
      by decide +kernel) i positive

set_option maxHeartbeats 3200000 in
theorem loopReplay {base : Val} (c : Call base) (remaining : Nat) (bound : remaining ≤ 256)
    {s : Cpu} {prior : List Event}
    (path : NativePath base c.borrowed c.cpu prior s)
    (cursor : LoopBoundary c s remaining)
    (snapshotBytes : pointAt s (snapshot c.cpu).base = pointAt c.cpu (inputRegion c.cpu).base)
    (refinement : Prefix (scalarAt c.cpu (scalarRegion c.cpu).base) (pointAt c.cpu (inputRegion c.cpu).base)
      (pointAt s (accumulatorRegion c.cpu).base) c.inputValid (256 - remaining)) :
    ∃ t events, NativePath base c.borrowed s events t ∧ events.length ≤ 3432 * remaining ∧
      LoopBoundary c t 0 ∧ LoopTrace c remaining s t events ∧
      Result (scalarAt c.cpu (scalarRegion c.cpu).base) (pointAt c.cpu (inputRegion c.cpu).base)
        (pointAt t (accumulatorRegion c.cpu).base) c.inputValid ∧
      ∀ p, ¬(roundScratch c.cpu).Contains p → t.mem.read p = s.mem.read p := by
  induction remaining generalizing s prior with
  | zero =>
    exact ⟨s, [], .nil _, by simp, cursor, .done s, prefix_complete refinement, fun _ _ => rfl⟩
  | succ n ih =>
    let i : Fin 256 := ⟨n, by omega⟩
    have entryPC : s.rip = base + 363#64 := by simpa using cursor.pc
    have ready : RoundInputs c s i :=
      ⟨entryPC, cursor.sp, cursor.live, cursor.idx (by omega), cursor.scalar, cursor.dest⟩
    have right : WellFormed (pointAt s (snapshot c.cpu).base) := snapshotBytes.symm ▸ c.inputValid
    obtain ⟨m, first, round, count, trace, doubled, added, mathDouble, mathAdd, result⟩ :=
      roundReplay c path i ready refinement.1 right
    have step := trace.exit
    have mCursor : LoopBoundary c m n := by
      refine ⟨?_, step.sp, step.live, ?_, step.scalar, step.dest⟩
      · by_cases hz : n = 0
        · subst n; exact step.pc
        · have positive : 0 < i.val := by dsimp [i]; omega
          simpa [hz, positive] using step.pc
      · intro nonzero
        exact step.counter.trans (decrement i nonzero)
    have original : pointAt m (snapshot c.cpu).base = pointAt c.cpu (inputRegion c.cpu).base :=
      (roundKeepsSnapshot c step.frame).trans snapshotBytes
    rw [snapshotBytes] at mathAdd
    rw [scalarPreserved c path] at result
    have next := prefix_next (show 256 - (n+1) < 256 by omega) refinement mathDouble mathAdd
    have indexShape : 255 - (256 - (n+1)) = i.val := by dsimp [i]; omega
    have processed : 256 - (n+1) + 1 = 256 - n := by omega
    rw [indexShape, processed, ← result] at next
    obtain ⟨t, rest, tail, laterCount, returnPoint, tailTrace, value, frame⟩ :=
      ih (by omega) (path.append round) mCursor original next
    refine ⟨t, first ++ rest, round.append tail, ?_, returnPoint, .step i rfl trace tailTrace, value, ?_⟩
    · rw [List.length_append, Nat.mul_succ]
      omega
    · intro p hp
      exact (frame p hp).trans (step.frame p hp)

structure Accumulation {base : Val} (c : Call base) (out : Cpu) (events : List Event) : Prop where
  path : NativePath base c.borrowed c.cpu events out
  bound : events.length ≤ 878650
  finish : LoopBoundary c out 0
  result : Result (scalarAt c.cpu (scalarRegion c.cpu).base) (pointAt c.cpu (inputRegion c.cpu).base)
    (pointAt out (accumulatorRegion c.cpu).base) c.inputValid
  trace : ∃ rounds, LoopTrace c 256 (mulEntered c.cpu) out rounds ∧ events = entryEvents c.cpu ++ rounds
  frame : ∀ p, ¬(roundScratch c.cpu).Contains p → out.mem.read p = (mulEntered c.cpu).mem.read p

theorem accumulate {base : Val} (c : Call base) : ∃ t events, Accumulation c t events := by
  have boot := startReplay c
  have h := boot.inputs
  have initial : LoopBoundary c (mulEntered c.cpu) 256 :=
    ⟨h.pc, h.sp, h.live, fun _ => h.idx, h.scalar, h.dest⟩
  have zero : Prefix (scalarAt c.cpu (scalarRegion c.cpu).base) (pointAt c.cpu (inputRegion c.cpu).base)
      (pointAt (mulEntered c.cpu) (accumulatorRegion c.cpu).base) c.inputValid 0 := by
    rw [boot.zero]
    exact prefix_initial c.inputValid neutralValid neutralAffine
  obtain ⟨t, trace, path, budget, finish, paired, result, frame⟩ :=
    loopReplay c 256 (Nat.le_refl _) boot.path initial boot.snapshot zero
  exact ⟨t, _, ⟨boot.path.append path, by rw [List.length_append, boot.count]; omega,
    finish, result, ⟨trace, paired, rfl⟩, frame⟩⟩

#print axioms loopReplay

end Crypto.Ed25519.PointMul.X86_64
