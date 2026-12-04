import Proofs.BlsFp2Sub.RISCVReplay

namespace Crypto.BlsFp2Sub.RISCV64

open Crypto.BlsFp2Add.RISCV64 (args enter callOffset reservedMemory lowerSetup lower_setup upperSetup upper_setup)
open Crypto.RISCV64 (CPU Reg Access)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations observations_append runDecoded run_append)
open Crypto.P256.ModAdd.RISCV64 (SizedWindows sizedPhaseChecked sized_phase_grants)
open Crypto.Poly1305.RISCV64 (callerLeave)
open Crypto.BlsFpSub.RISCV64 (CallGrants call_grants)

theorem no_windows {s : CPU} {ops : List Op}
    (checked : sizedPhaseChecked 112 [] [] ops = true) : DataGrants ops s :=
  sized_phase_grants ⟨by simp, by simp⟩ checked

private theorem frame_writes {start curr : CPU} (grants : Permissions start curr)
    (sp : curr.reg 2#5 = (stack start).base) : SizedWindows 112 [] [2] curr := by
  refine ⟨by simp, ?_⟩
  intro r member off aligned fits
  have eq : r = 2#5 := by simpa using member
  subst r
  rw [sp]
  exact grants.stackWrite off aligned fits

private theorem frame_reads {start curr : CPU} (grants : Permissions start curr)
    (sp : curr.reg 2#5 = (stack start).base) : SizedWindows 112 [2] [] curr := by
  refine ⟨?_, by simp⟩
  intro r member off aligned fits
  have eq : r = 2#5 := by simpa using member
  subst r
  rw [sp]
  exact grants.stackRead off aligned fits

private def coefficientOffset (high : Bool) : Nat := if high then 48 else 0

private theorem coefficient_fit (high : Bool) {off : Nat} (fits : off + 8 ≤ 48) :
    coefficientOffset high + off + 8 ≤ 96 := by cases high <;> simp [coefficientOffset] <;> omega

private theorem coefficient_alignment (high : Bool) {off : Nat} (aligned : off % 8 = 0) :
    (coefficientOffset high + off) % 8 = 0 := by cases high <;> simp [coefficientOffset, Nat.add_mod, aligned]

private theorem coefficient_grants {start curr : CPU} (grants : Permissions start curr) (high : Bool)
    (dst : curr.reg 10#5 = (destination start).base + BitVec.ofNat 64 (coefficientOffset high))
    (a : curr.reg 11#5 = (left start).base + BitVec.ofNat 64 (coefficientOffset high))
    (b : curr.reg 12#5 = (right start).base + BitVec.ofNat 64 (coefficientOffset high))
    (fixed : curr.pc = calleeAddr start) : CallGrants curr := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro off h fit
    rw [a, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact grants.left _ (coefficient_alignment high h) (coefficient_fit high fit)
  · intro off h fit
    rw [b, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact grants.right _ (coefficient_alignment high h) (coefficient_fit high fit)
  · intro off h fit
    rw [fixed]
    exact grants.table off h fit
  · intro off h fit
    rw [dst, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact grants.result _ (coefficient_alignment high h) (coefficient_fit high fit)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem run {s : CPU} (boundary : Boundary s) (placed : Placed s s) (allowed : Permissions s s) :
    Path s s (observation s) (execute s) := by
  let allocated := runDecoded allocate s
  let lower := lowerSetup s
  let low := firstCall s
  let middle := afterFirst s
  let upper := upperSetup middle
  let high := lastCall s
  let finished := afterLast s
  let restored := runDecoded loadSaved finished
  have entryPC : s.pc = Image.addr s .caller + BitVec.ofNat 64 0 := by simp [Image.addr]
  have alloc := Path.one placed .caller path_checks.1 entryPC (no_windows effect_checks.1)
  have stackPC : allocated.pc = Image.addr s .caller + BitVec.ofNat 64 2 := (after_allocate s).1
  have stackGrants := frame_writes (alloc.keeps_permissions allowed) (after_allocate s).2
  have stackPart := Path.one (alloc.keeps_placed placed) .caller path_checks.2.1 stackPC
    (sized_phase_grants stackGrants effect_checks.2.1)
  have entry : Path s s (observations enter s) lower := by
    unfold lower lowerSetup
    rw [enter_parts, run_append, observations_append]
    exact alloc.append stackPart
  have ready := lower_setup s
  have atLow : lower.pc = Image.addr s .caller + BitVec.ofNat 64 40 := ready.pc
  have lowBranch : Path s lower (observations [callInstruction false] lower) low :=
    Path.one (entry.keeps_placed placed) .caller path_checks.2.2.1 atLow
      (no_windows effect_checks.2.2.2.1)
  have throughLow := entry.append lowBranch
  have lowTarget : low.pc = calleeAddr s := dispatch_target s false lower ready.pc
  have initialArgs : CallGrants low := by
    have dst := (dispatch_reg false lower 10#5 (by decide)).trans ready.dst
    have leftArg := (dispatch_reg false lower 11#5 (by decide)).trans ready.left
    have rightArg := (dispatch_reg false lower 12#5 (by decide)).trans ready.right
    have zero : BitVec.ofNat 64 (coefficientOffset false) = 0#64 := rfl
    apply coefficient_grants (throughLow.keeps_permissions allowed) false _ _ _ lowTarget
    · simpa only [zero, BitVec.add_zero] using dst
    · simpa only [zero, BitVec.add_zero] using leftArg
    · simpa only [zero, BitVec.add_zero] using rightArg
  have leafA : Path s low (observations leafCode low) middle := by
    have pc : low.pc = Image.addr s .fpSub + BitVec.ofNat 64 0 := by simpa [Image.addr] using lowTarget
    exact Path.one (throughLow.keeps_placed placed) .fpSub Crypto.BlsFpSub.RISCV64.checked_image pc (call_grants initialArgs)
  have throughFirst := throughLow.append leafA
  have first := first_effect s boundary
  have middlePC : middle.pc = Image.addr s .caller + BitVec.ofNat 64 44 := first.pc
  have setUpper : Path s middle (observations setupUpperCode middle) upper :=
    Path.one (throughFirst.keeps_placed placed) .caller path_checks.2.2.2.1 middlePC
      (no_windows effect_checks.2.2.1)
  have throughSet := throughFirst.append setUpper
  have argsEffect := upper_setup middle
  have atUpper : upper.pc = Image.addr s .caller + BitVec.ofNat 64 56 := by
    rw [argsEffect.2.1, first.pc, BitVec.add_assoc]
    rfl
  have highBranch : Path s upper (observations [callInstruction true] upper) high :=
    Path.one (throughSet.keeps_placed placed) .caller path_checks.2.2.2.2.1 atUpper
      (no_windows effect_checks.2.2.2.2.1)
  have throughHigh := throughSet.append highBranch
  have highTarget : high.pc = calleeAddr s := dispatch_target s true upper atUpper
  have upperArgs : CallGrants high := by
    have dst := ((dispatch_reg true upper 10#5 (by decide)).trans argsEffect.2.2.2.1).trans
      (congrArg (· + 48#64) first.dst)
    have leftArg := ((dispatch_reg true upper 11#5 (by decide)).trans argsEffect.2.2.2.2.1).trans
      (congrArg (· + 48#64) first.left)
    have rightArg := ((dispatch_reg true upper 12#5 (by decide)).trans argsEffect.2.2.2.2.2).trans
      (congrArg (· + 48#64) first.right)
    exact coefficient_grants (throughHigh.keeps_permissions allowed) true dst leftArg rightArg highTarget
  have leafB : Path s high (observations leafCode high) finished := by
    have pc : high.pc = Image.addr s .fpSub + BitVec.ofNat 64 0 := by simpa [Image.addr] using highTarget
    exact Path.one (throughHigh.keeps_placed placed) .fpSub Crypto.BlsFpSub.RISCV64.checked_image pc (call_grants upperArgs)
  have throughLast := throughHigh.append leafB
  have last := last_effect s boundary
  have finishedPC : finished.pc = Image.addr s .caller + BitVec.ofNat 64 60 := last.pc
  have readBack : Path s finished (observations loadSaved finished) restored :=
    Path.one (throughLast.keeps_placed placed) .caller path_checks.2.2.2.2.2.1 finishedPC
      (sized_phase_grants (frame_reads (throughLast.keeps_permissions allowed) last.stack) effect_checks.2.2.2.2.2.1)
  have restoredPC : restored.pc = Image.addr s .caller + BitVec.ofNat 64 86 := by
    have advanced := Crypto.AES128CTR.RISCV64.linear_run_pc loadSaved finished (by decide +kernel)
    rw [advanced, last.pc, BitVec.add_assoc]
    rfl
  have ret := Path.one (readBack.keeps_placed (throughLast.keeps_placed placed)) .caller path_checks.2.2.2.2.2.2 restoredPC
    (no_windows effect_checks.2.2.2.2.2.2)
  have leave : Path s finished (observations ((callerLeave 0).map .core) finished) (execute s) := by
    unfold execute
    rw [leave_parts, observations_append, run_append]
    exact readBack.append ret
  exact throughLast.append leave

end Crypto.BlsFp2Sub.RISCV64
