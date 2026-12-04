import Proofs.X25519.ARM64PublicCalls

namespace Crypto.X25519.Ladder.ARM64

open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine_permitted localInstruction)
open Crypto.AES128CTR.ARM64 (PublicRegisters checkPublicTransfer checkPublicFragment public_transfer
  replay_public needsFlags)

private theorem no_flags {code : List Arm64.Instr} {s t : Arm64.State} (none : needsFlags code = false) :
    needsFlags code = true → s.pstate = t.pstate := by rw [none]; simp

theorem PairedReplay.ofLocal {base : BitVec 64} {program : Arm64.Program} {s t outS outT : Arm64.State}
    {known : List (BitVec 5)} {code : List Arm64.Instr} {left right : List InstructionObservation}
    (x : Replay program s code left outS) (y : Replay program t code right outT)
    (linked : ImageAt base program) (allowed : code.all localInstruction = true)
    (same : PublicRegisters known s t) (flags : needsFlags code = false)
    (checked : checkPublicFragment known code = true) :
    PairedReplay base s t outS outT ∧ PublicRegisters known outS outT := by
  obtain ⟨events, final⟩ := replay_public x y same (no_flags flags) checked
  exact ⟨⟨_, LinkedReplay.ofLocal x linked allowed, events ▸ LinkedReplay.ofLocal y linked allowed⟩, final⟩

private theorem mask_prefix_public {base : BitVec 64}
    {s t outS outT : Arm64.State} {left right : List InstructionObservation}
    (x : Replay (image base) s (setupIndex ++ [fetchLimb]) left outS)
    (y : Replay (image base) t (setupIndex ++ [fetchLimb]) right outT)
    (same : PublicRegisters [21] s t) :
    left = right ∧ PublicRegisters [21] outS outT := by
  cases x with
  | step _ _ _ xa =>
    cases y with
    | step _ _ _ ya =>
      have first : checkPublicTransfer [21] [9, 21] setupIndex[0] false = true := by decide +kernel
      obtain ⟨eventA, current, _⟩ :=
        public_transfer (tail := [setupIndex[1], fetchLimb]) same (no_flags rfl) first xa.running ya.running
      cases xa with
      | step _ _ _ xb =>
        cases ya with
        | step _ _ _ yb =>
          have second : checkPublicTransfer [9, 21] [9, 10, 21] setupIndex[1] false = true := by decide +kernel
          obtain ⟨eventB, address, _⟩ :=
            public_transfer (tail := [fetchLimb]) current (no_flags rfl) second xb.running yb.running
          cases xb with
          | step _ _ _ restA =>
            cases yb with
            | step _ _ _ restB =>
              have third : checkPublicTransfer [9, 10, 21] [21] fetchLimb false = true := by decide +kernel
              obtain ⟨eventC, final, _⟩ :=
                public_transfer (tail := []) address (no_flags rfl) third restA.running restB.running
              cases restA
              cases restB
              exact ⟨congrArg₂ List.cons eventA
                (congrArg₂ List.cons eventB (congrArg₂ List.cons eventC rfl)), final⟩

private theorem shift_public {s t : Arm64.State} (same : PublicRegisters [21] s t) :
    instructionObservation indexedShift s = instructionObservation indexedShift t ∧
      PublicRegisters [21] (execute indexedShift s) (execute indexedShift t) := by
  have x := indexedShift_effect s
  have y := indexedShift_effect t
  refine ⟨?_, ?_⟩
  · change (⟨s.pc, (execute indexedShift s).pc, s.sp, (execute indexedShift s).sp, []⟩ : InstructionObservation) =
      ⟨t.pc, (execute indexedShift t).pc, t.sp, (execute indexedShift t).sp, []⟩
    rw [x, y, pc_advance, pc_advance]
    change (⟨s.pc, s.pc + 4, s.sp, s.sp, []⟩ : InstructionObservation) =
      ⟨t.pc, t.pc + 4, t.sp, t.sp, []⟩
    rw [same.pc, same.stack]
  · rw [x, y]
    refine ⟨?_, same.stack, ?_⟩
    · change s.pc + 4 = t.pc + 4
      rw [same.pc]
    · intro reg hit
      obtain rfl := List.mem_singleton.mp hit
      rw [reg_advance, reg_advance]
      exact same.values 21 (by simp)

theorem paired_mask {base : BitVec 64} {s t : Arm64.State} {s0 t0 s1 t1 : Arm64.State}
    {lp rp ls rs : List InstructionObservation}
    (beforeS : Replay (image base) s (setupIndex ++ [fetchLimb]) lp s0)
    (beforeT : Replay (image base) t (setupIndex ++ [fetchLimb]) rp t0)
    (afterS : Replay (image base) s0 (indexedShift :: maskTail) ls s1)
    (afterT : Replay (image base) t0 (indexedShift :: maskTail) rs t1)
    (same : PublicRegisters [21] s t) :
    PairedReplay base s t s1 t1 ∧ PublicRegisters [21] s1 t1 := by
  obtain ⟨startTrace, address⟩ := mask_prefix_public beforeS beforeT same
  have prefixForms := checkStraightLine_permitted mask_replay_bytes.1
  have start : PairedReplay base s t s0 t0 :=
    ⟨_, LinkedReplay.ofLocal beforeS .ladder prefixForms, startTrace ▸ LinkedReplay.ofLocal beforeT .ladder prefixForms⟩
  cases afterS with
  | step ls declared fetched scalarA =>
    cases afterT with
    | step rs declaredB fetchedB scalarB =>
      obtain ⟨shift, selected⟩ := shift_public address
      obtain ⟨⟨events, tailA, tailB⟩, done⟩ := PairedReplay.ofLocal scalarA scalarB .ladder
        (checkStraightLine_permitted mask_replay_bytes.2.2) selected (by decide +kernel) (by decide +kernel)
      have final : PairedReplay base s0 t0 s1 t1 :=
        ⟨instructionObservation indexedShift s0 :: events,
          .step .indexed ls .ladder declared fetched tailA,
          shift ▸ LinkedReplay.step .indexed rs .ladder declaredB fetchedB tailB⟩
      exact ⟨start.append final, done⟩

private theorem WorkCalls.public_pc {base : BitVec 64} {i length : Nat} {s t outS outT : Arm64.State}
    (x : WorkCalls base i length s outS) (y : WorkCalls base i length t outT)
    (pc : s.pc = t.pc) : outS.pc = outT.pc := by
  induction x generalizing t outT with
  | nil => cases y; exact pc
  | cons _ first _ ih =>
    cases y with
    | cons _ other rest =>
      exact ih rest (first.returned.trans other.returned.symm)

private theorem SwapPairAt.public_counter {base : BitVec 64} {i j : Fin 24}
    {s t outS outT : Arm64.State} {swapS swapT : Bool}
    (one : SwapPairAt base i j swapS s outS) (two : SwapPairAt base i j swapT t outT)
    (same : PublicRegisters [21] s t) : PublicRegisters [21] outS outT := by
  refine ⟨one.pc.trans two.pc.symm, one.sp.trans (same.stack.trans two.sp.symm), ?_⟩
  intro reg member
  obtain rfl := List.mem_singleton.mp member
  exact (one.kept 21 (by decide) (by decide)).trans
    ((same.values 21 (by simp)).trans (two.kept 21 (by decide) (by decide)).symm)

private theorem WorkCalls.public_counter {base : BitVec 64} {i length : Nat} {s t outS outT : Arm64.State}
    (x : WorkCalls base i length s outS) (y : WorkCalls base i length t outT)
    (same : PublicRegisters [21] s t) : PublicRegisters [21] outS outT := by
  refine ⟨x.public_pc y same.pc, x.keeps_sp.trans (same.stack.trans y.keeps_sp.symm), ?_⟩
  intro reg member
  obtain rfl := List.mem_singleton.mp member
  exact (x.keeps_reg 21 (by decide) (by decide)).trans
    ((same.values 21 (by simp)).trans (y.keeps_reg 21 (by decide) (by decide)).symm)

private theorem forget_counters {s t : Arm64.State} {known : List (BitVec 5)}
    (same : PublicRegisters known s t) : PublicRegisters [] s t :=
  ⟨same.pc, same.stack, by simp⟩

theorem RoundRun.paired {base : BitVec 64} {s t outS outT : Arm64.State}
    {scalarA scalarB : Nat} {i : Fin 255} {previousS previousT : Bool}
    (x : RoundRun base s outS scalarA i previousS) (y : RoundRun base t outT scalarB i previousT)
    (same : PublicRegisters [21] s t) :
    PairedReplay base s t outS outT ∧ PublicRegisters [21] outS outT := by
  obtain ⟨_, _, prefixS, maskS⟩ := x.maskPath
  obtain ⟨_, _, prefixT, maskT⟩ := y.maskPath
  obtain ⟨masks, afterMask⟩ := paired_mask prefixS prefixT maskS maskT same
  obtain ⟨_, _, swapS, ⟨_, rememberS⟩, workS, ⟨_, latchS⟩⟩ := x.calls
  obtain ⟨_, _, swapT, ⟨_, rememberT⟩, workT, ⟨_, latchT⟩⟩ := y.calls
  have swaps := swapS.paired swapT (forget_counters afterMask)
  obtain ⟨remembered, afterRemember⟩ := PairedReplay.ofLocal rememberS rememberT .ladder (by decide +kernel)
    (swapS.public_counter swapT afterMask) (by decide +kernel) (by decide +kernel)
  have fields := workS.paired workT (forget_counters afterRemember) latchS.running latchT.running
  obtain ⟨latch, next⟩ := PairedReplay.ofLocal latchS latchT .ladder
    (checkStraightLine_permitted loop_control_bytes.2.1) (workS.public_counter workT afterRemember)
    (by decide +kernel) (by decide +kernel)
  exact ⟨masks.append (swaps.append (remembered.append (fields.append latch))), next⟩

theorem LoopRun.paired {base : BitVec 64} {s t outS outT : Arm64.State}
    {scalarA scalarB n : Nat} {previousS previousT lastS lastT : Bool}
    (x : LoopRun base scalarA n previousS s lastS outS)
    (y : LoopRun base scalarB n previousT t lastT outT)
    (same : PublicRegisters [21] s t) :
    PairedReplay base s t outS outT ∧ PublicRegisters [21] outS outT := by
  induction x generalizing previousT t lastT outT with
  | last round =>
    cases y with
    | last other => exact round.paired other same
  | more _ round _ ih =>
    cases y with
    | more _ other tail =>
      obtain ⟨startTrace, next⟩ := round.paired other same
      obtain ⟨restTrace, final⟩ := ih tail next
      exact ⟨startTrace.append restTrace, final⟩

end Crypto.X25519.Ladder.ARM64
