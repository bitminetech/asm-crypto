import Proofs.Poly1305.X86TraceFragment

namespace Crypto.Poly1305.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Event byteView byteView_read64)

structure SamePointers (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  stack : s.regs.get .rsp = t.regs.get .rsp
  output : s.regs.get .rdi = t.regs.get .rdi
  input : s.regs.get .rsi = t.regs.get .rsi

structure SameCycle (s t : Cpu) : Prop extends SamePointers s t where
  count : remaining s = remaining t

structure CopyEntry (s : Cpu) : Prop where
  live : s.ms = none
  index : s.regs.get .rdx = 0#64
  target : canonical s.rip = true
  nonzero : 0 < remaining s
  short : remaining s < 16
  separate : ∀ i < remaining s, 16 ≤ (s.regs.get .rsi + BitVec.ofNat 64 i - s.regs.get .rsp).toNat

private theorem copies_public (s t : Cpu) (n : Nat) (same : SameCycle s t)
    (left : CopyEntry s) (right : CopyEntry t) (fits : n ≤ remaining s) :
    observations (tailCopyCode n) s = observations (tailCopyCode n) t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let a := execute (tailCopyCode n) s
    let b := execute (tailCopyCode n) t
    have beforeA : TailPrefix s a n :=
      copy_tail_prefix s n left.live left.index left.target left.nonzero left.short (by omega) left.separate
    have beforeB : TailPrefix t b n :=
      copy_tail_prefix t n right.live right.index right.target right.nonzero right.short (by rw [← same.count]; omega) right.separate
    have afterA := copy_tail_prefix s (n + 1) left.live left.index left.target left.nonzero left.short fits left.separate
    have afterB := copy_tail_prefix t (n + 1) right.live right.index right.target right.nonzero right.short
      (by rwa [← same.count]) right.separate
    have pc : a.rip = b.rip := by rw [beforeA.pc, beforeB.pc, if_pos (by omega : n < remaining s),
        if_pos (by rw [← same.count]; omega : n < remaining t), same.pc]
    have stack : a.regs.get .rsp = b.regs.get .rsp := by
      rw [beforeA.regs .rsp (by decide) (by decide), beforeB.regs .rsp (by decide) (by decide), same.stack]
    have source : a.regs.get .rsi = b.regs.get .rsi := by
      rw [beforeA.regs .rsi (by decide) (by decide), beforeB.regs .rsi (by decide) (by decide), same.input]
    have tail := fragment_public copy_checked pc
      (show (execute copyTailByte a).ms = none from by simpa only [tailCopyCode, execute_append] using afterA.live)
      (show (execute copyTailByte b).ms = none from by simpa only [tailCopyCode, execute_append] using afterB.live)
      (by rw [copy_data a beforeA.live, copy_data b beforeB.live, stack, source, beforeA.index, beforeB.index])
    simp only [tailCopyCode, observations_append, ih (by omega), tail, a, b]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem tail_public (s t : Cpu) (same : SameCycle s t) (liveS : s.ms = none) (liveT : t.ms = none)
    (targetS : canonical (s.rip + 19#64) = true) (targetT : canonical (t.rip + 19#64) = true)
    (nonzero : 0 < remaining s) (short : remaining s < 16)
    (sepS : ∀ i < remaining s, 16 ≤ (s.regs.get .rsi + BitVec.ofNat 64 i - s.regs.get .rsp).toNat)
    (sepT : ∀ i < remaining t, 16 ≤ (t.regs.get .rsi + BitVec.ofNat 64 i - t.regs.get .rsp).toNat) :
    observations (prepareTailCode (remaining s)) s = observations (prepareTailCode (remaining s)) t := by
  let a := execute clearTail s
  let b := execute clearTail t
  obtain ⟨_, pcA, regsA, liveA⟩ := clear_tail s liveS
  obtain ⟨_, pcB, regsB, liveB⟩ := clear_tail t liveT
  have clear := fragment_public clear_checked same.pc liveA liveB (by rw [clear_data s liveS, clear_data t liveT, same.stack])
  have stableA (r : GPR) (other : r ≠ .rdx) : a.regs.get r = s.regs.get r := by
    rw [regsA, Regs.get_set_ne _ _ _ _ (Ne.symm other)]
  have stableB (r : GPR) (other : r ≠ .rdx) : b.regs.get r = t.regs.get r := by
    rw [regsB, Regs.get_set_ne _ _ _ _ (Ne.symm other)]
  have countA : remaining a = remaining s := congrArg BitVec.toNat (stableA .rcx (by decide))
  have countB : remaining b = remaining t := congrArg BitVec.toNat (stableB .rcx (by decide))
  have ready : SameCycle a b := by
    refine ⟨⟨by rw [pcA, pcB, same.pc], by rw [stableA .rsp (by decide), stableB .rsp (by decide), same.stack],
      by rw [stableA .rdi (by decide), stableB .rdi (by decide), same.output],
      by rw [stableA .rsi (by decide), stableB .rsi (by decide), same.input]⟩, by rw [countA, countB, same.count]⟩
  have sideA : CopyEntry a := by
    refine ⟨liveA, by rw [regsA, Regs.get_set_same], by rw [pcA]; exact targetS,
      by rw [countA]; exact nonzero, by rw [countA]; exact short, ?_⟩
    intro i hi
    rw [stableA .rsi (by decide), stableA .rsp (by decide)]
    exact sepS i (by rwa [countA] at hi)
  have sideB : CopyEntry b := by
    refine ⟨liveB, by rw [regsB, Regs.get_set_same], by rw [pcB]; exact targetT,
      by rw [countB, ← same.count]; exact nonzero, by rw [countB, ← same.count]; exact short, ?_⟩
    intro i hi
    rw [stableB .rsi (by decide), stableB .rsp (by decide)]
    exact sepT i (by rwa [countB] at hi)
  have copies := copies_public a b (remaining s) ready sideA sideB (by rw [countA])
  let aa := execute (tailCopyCode (remaining s)) a
  let bb := execute (tailCopyCode (remaining s)) b
  have finalA : TailPrefix a aa (remaining s) :=
    copy_tail_prefix a _ liveA sideA.index sideA.target sideA.nonzero sideA.short (by rw [countA]) sideA.separate
  have finalB : TailPrefix b bb (remaining s) :=
    copy_tail_prefix b _ liveB sideB.index sideB.target sideB.nonzero sideB.short (by rw [countB, ← same.count]) sideB.separate
  have branch : aa.rip = bb.rip := by rw [finalA.pc, finalB.pc, ← ready.count, ready.pc]
  have selector := fragment_public select_checked branch (select_tail aa finalA.live).2.2.1
    (select_tail bb finalB.live).2.2.1 (by rw [select_data aa, select_data bb])
  simp only [prepareTailCode, observations_append, execute_append, clear, copies, selector, a, b, aa, bb]

private theorem stable_cycle {s t : Cpu} (same : SameCycle s t)
    {a b : Cpu} (pcA : a.rip = s.rip + 9#64) (pcB : b.rip = t.rip + 9#64)
    (regsA : a.regs = s.regs) (regsB : b.regs = t.regs) : SameCycle a b := by
  exact ⟨⟨by rw [pcA, pcB, same.pc], by rw [regsA, regsB, same.stack],
    by rw [regsA, regsB, same.output], by rw [regsA, regsB, same.input]⟩, by
    change (a.regs.get .rcx).toNat = (b.regs.get .rcx).toNat
    rw [regsA, regsB]
    exact same.count⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem setup_public (s t : Cpu) (same : SameCycle s t) (liveS : s.ms = none) (liveT : t.ms = none)
    (targetsS : CycleTargets s) (targetsT : CycleTargets t) (active : 0 < remaining s)
    (sepS : ∀ i < remaining s, 16 ≤ (s.regs.get .rsi + BitVec.ofNat 64 i - s.regs.get .rsp).toNat)
    (sepT : ∀ i < remaining t, 16 ≤ (t.regs.get .rsi + BitVec.ofNat 64 i - t.regs.get .rsp).toNat) :
    observations (cycleSetup (remaining s)) s = observations (cycleSetup (remaining s)) t := by
  let a := execute zeroGuard s
  let b := execute zeroGuard t
  obtain ⟨pcA, regsA, _, liveA⟩ := zero_guard s liveS targetsS.done
  obtain ⟨pcB, regsB, _, liveB⟩ := zero_guard t liveT targetsT.done
  have nonzeroS : s.regs.get .rcx ≠ 0#64 := by intro eq; simp [remaining, eq] at active
  have nonzeroT : t.regs.get .rcx ≠ 0#64 := by
    intro eq
    rw [same.count] at active
    simp [remaining, eq] at active
  have movedA : a.rip = s.rip + 9#64 := by rw [pcA, if_neg nonzeroS]
  have movedB : b.rip = t.rip + 9#64 := by rw [pcB, if_neg nonzeroT]
  have zero := fragment_public zero_checked same.pc liveA liveB (by rw [zero_data s, zero_data t])
  have stable := stable_cycle same movedA movedB regsA regsB
  have targetA : canonical (a.rip + 48#64) = true := by rw [movedA, BitVec.add_assoc]; exact targetsS.full
  have targetB : canonical (b.rip + 48#64) = true := by rw [movedB, BitVec.add_assoc]; exact targetsT.full
  let aa := execute fullGuard a
  let bb := execute fullGuard b
  obtain ⟨testedA, testRegsA, _, endA⟩ := full_guard a liveA targetA
  obtain ⟨testedB, testRegsB, _, endB⟩ := full_guard b liveB targetB
  have branch := fragment_public full_checked stable.pc endA endB (by rw [full_data a, full_data b])
  have regsAA : aa.regs = s.regs := testRegsA.trans regsA
  have regsBB : bb.regs = t.regs := testRegsB.trans regsB
  have countA : remaining a = remaining s := congrArg (fun r => (r.get .rcx).toNat) regsA
  have countB : remaining b = remaining t := congrArg (fun r => (r.get .rcx).toNat) regsB
  by_cases short : remaining s < 16
  · have nextA : aa.rip = s.rip + 15#64 := by
      rw [testedA, countA, if_neg (by omega), movedA, BitVec.add_assoc]
      rfl
    have nextB : bb.rip = t.rip + 15#64 := by
      rw [testedB, countB, if_neg (by rw [← same.count]; omega), movedB, BitVec.add_assoc]
      rfl
    have nextCountA : remaining aa = remaining s := congrArg (fun r => (r.get .rcx).toNat) regsAA
    have nextCountB : remaining bb = remaining t := congrArg (fun r => (r.get .rcx).toNat) regsBB
    have twin : SameCycle aa bb := ⟨⟨by rw [nextA, nextB, same.pc], by rw [regsAA, regsBB, same.stack],
      by rw [regsAA, regsBB, same.output], by rw [regsAA, regsBB, same.input]⟩,
      nextCountA.trans (same.count.trans nextCountB.symm)⟩
    have tail := tail_public aa bb twin endA endB
      (by rw [nextA, BitVec.add_assoc]; exact targetsS.copy) (by rw [nextB, BitVec.add_assoc]; exact targetsT.copy)
      (by rw [nextCountA]; exact active) (by rw [nextCountA]; exact short)
      (fun i hi => by rw [regsAA]; exact sepS i (by rwa [nextCountA] at hi))
      (fun i hi => by rw [regsBB]; exact sepT i (by rwa [nextCountB] at hi))
    have equalTail : observations (prepareTailCode (remaining s)) aa =
        observations (prepareTailCode (remaining s)) bb := by simpa only [nextCountA] using tail
    simp only [cycleSetup, if_pos short, observations_append, execute_append, zero, branch, equalTail, a, b, aa, bb]
  · simp only [cycleSetup, if_neg short, List.append_nil, observations_append, zero, branch, a, b]

attribute [local irreducible] blockCycle arithmeticPath cycleSetup

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7800000 in
private theorem cycle_public (s t : Cpu) (padS padT : Bool) (same : SameCycle s t) (liveS : s.ms = none)
    (liveT : t.ms = none) (targetsS : CycleTargets s) (targetsT : CycleTargets t) (active : 0 < remaining s)
    (keysS : BlockRegisters s padS) (keysT : BlockRegisters t padT)
    (sepS : ∀ i < remaining s, 16 ≤ (s.regs.get .rsi + BitVec.ofNat 64 i - s.regs.get .rsp).toNat)
    (sepT : ∀ i < remaining t, 16 ≤ (t.regs.get .rsi + BitVec.ofNat 64 i - t.regs.get .rsp).toNat) :
    observations (blockCycle (remaining s)) s = observations (blockCycle (remaining s)) t := by
  let a := execute (cycleSetup (remaining s)) s
  let b := execute (cycleSetup (remaining s)) t
  have sa : CycleInput s a := cycle_setup s liveS targetsS active sepS
  have sb : CycleInput t b := by
    change CycleInput t (execute (cycleSetup (remaining s)) t)
    rw [same.count]
    exact cycle_setup t liveT targetsT (by rwa [← same.count]) sepT
  have setup := setup_public s t same liveS liveT targetsS targetsT active sepS sepT
  have stack : a.regs.get .rsp = b.regs.get .rsp := by
    rw [sa.regs .rsp (by simp [setupKept]), sb.regs .rsp (by simp [setupKept]), same.stack]
  have source : a.regs.get .rsi = b.regs.get .rsi := by rw [sa.source, sb.source, same.count, same.stack, same.input]
  have pair : a.rip = b.rip := by rw [sa.pc, sb.pc, same.pc]
  have ma := arithmetic_effects a sa.live
  have mb := arithmetic_effects b sb.live
  have math := fragment_public arithmetic_checked pair ma.2.2.1 mb.2.2.1
    (by rw [arithmetic_data a sa.live, arithmetic_data b sb.live, stack, source])
  let aa := execute arithmeticPath a
  let bb := execute arithmeticPath b
  have one := run_block_cycle s padS keysS liveS targetsS active sepS
  have two := run_block_cycle t padT keysT liveT targetsT (by rwa [← same.count]) sepT
  have again := fragment_public repeat_checked (show aa.rip = bb.rip by rw [ma.1, mb.1, pair])
    (show (execute [repeatBlocks] aa).ms = none by simpa only [blockCycle, execute_append] using one.live)
    (show (execute [repeatBlocks] bb).ms = none by
      rw [← same.count] at two
      simpa only [blockCycle, execute_append] using two.live)
    (by rw [repeat_data aa, repeat_data bb])
  simp only [blockCycle, observations_append, execute_append, setup, math, again, a, b, aa, bb]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8500000 in
private theorem loop_public (n : Nat) (s t : Cpu) (padS padT : Bool) (same : SameCycle s t)
    (count : remaining s = n) (liveS : s.ms = none) (liveT : t.ms = none)
    (targetsS : CycleTargets s) (targetsT : CycleTargets t)
    (keysS : BlockRegisters s padS) (keysT : BlockRegisters t padT)
    (sepS : ∀ i < remaining s, 16 ≤ (s.regs.get .rsi + BitVec.ofNat 64 i - s.regs.get .rsp).toNat)
    (sepT : ∀ i < remaining t, 16 ≤ (t.regs.get .rsi + BitVec.ofNat 64 i - t.regs.get .rsp).toNat) :
    observations (blockLoop n) s = observations (blockLoop n) t := by
  induction n using Nat.strong_induction_on generalizing s t with
  | h n ih =>
    by_cases empty : n = 0
    · simp [blockLoop, empty, observations]
    · have active : 0 < remaining s := by rw [count]; exact Nat.pos_of_ne_zero empty
      have both := cycle_public s t padS padT same liveS liveT targetsS targetsT active keysS keysT sepS sepT
      let a := execute (blockCycle n) s
      let b := execute (blockCycle n) t
      have stepA : CycleResult s a padS := by
        simpa only [a, count] using run_block_cycle s padS keysS liveS targetsS active sepS
      have stepB : CycleResult t b padT := by
        simpa only [b, ← same.count, count] using run_block_cycle t padT keysT liveT targetsT (by rwa [← same.count]) sepT
      have next : SameCycle a b := ⟨⟨by rw [stepA.pc, stepB.pc, same.pc], by rw [stepA.sp, stepB.sp, same.stack],
        by rw [stepA.state, stepB.state, same.output], by rw [stepA.source, stepB.source, same.count, same.input, same.stack]⟩,
        by rw [stepA.count, stepB.count, same.count]⟩
      have boundA : remaining a = n - 16 := by rw [stepA.count, count]
      have targetA : CycleTargets a := by
        exact ⟨by rw [stepA.pc]; exact targetsS.test, by rw [stepA.pc]; exact targetsS.done,
          by rw [stepA.pc]; exact targetsS.full, by rw [stepA.pc]; exact targetsS.copy⟩
      have targetB : CycleTargets b := by
        exact ⟨by rw [stepB.pc]; exact targetsT.test, by rw [stepB.pc]; exact targetsT.done,
          by rw [stepB.pc]; exact targetsT.full, by rw [stepB.pc]; exact targetsT.copy⟩
      have rest := ih (n - 16) (by omega) a b next boundA stepA.live stepB.live targetA targetB
        stepA.registers stepB.registers
        (fun i hi => by
          rw [stepA.count] at hi
          rw [stepA.source, stepA.sp, if_pos (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]
          exact sepS _ (by omega))
        (fun i hi => by
          rw [stepB.count] at hi
          rw [stepB.source, stepB.sp, if_pos (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]
          exact sepT _ (by omega))
      rw [blockLoop, if_neg empty, observations_append, observations_append]
      rw [count] at both
      rw [both]
      exact congrArg (observations (blockCycle n) t ++ ·) rest

structure SameBlocks (s t : Cpu) : Prop extends SamePointers s t where
  control : s.regs.get .rdx = t.regs.get .rdx
  count : inputCount s = inputCount t

private theorem serial_start (s : Cpu) (pad : Bool) (entry : BlocksEntry s pad) :
    let out := execute blocksEnter s
    EnteredBlocks s out ∧ BlockRegisters out pad ∧ CycleTargets out ∧
      ∀ i < inputCount s, 16 ≤ (out.regs.get .rsi + BitVec.ofNat 64 i - out.regs.get .rsp).toNat := by
  let out := execute blocksEnter s
  have regs := enter_blocks s entry.live (fun i hi => entry.stateScratch i (by omega)) entry.controlScratch
  have acc : blockAccumulator out = stateAccumulator (byteView s.mem) (s.regs.get .rdi) := by
    unfold blockAccumulator stateAccumulator
    rw [regs.lowAcc, regs.midAcc, regs.topAcc]
    simp [limb, byteView_read64]
  refine ⟨regs, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [regs.lowKey]; exact entry.lowKey
  · rw [regs.highKey]; exact entry.highKey
  · rw [regs.scaled, regs.highKey]; exact entry.scale
  · rw [← byteView_read64, regs.stack, regs.pad, entry.padBit]
  · rw [acc]; exact entry.reduced
  · rw [regs.pc]; exact entry.codeAddress 49 (by decide)
  · rw [regs.pc, BitVec.add_assoc]; exact entry.codeAddress 245 (by decide)
  · rw [regs.pc, BitVec.add_assoc]; exact entry.codeAddress 106 (by decide)
  · rw [regs.pc, BitVec.add_assoc]; exact entry.codeAddress 83 (by decide)
  · intro i hi
    rw [regs.source, regs.stack]
    exact Nat.le_trans (by decide) (entry.sourceScratch i hi)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12500000 in
theorem blocks_public {base : Word} {authA authB : Authority} {s t : Cpu} {left right : List Event}
    {padS padT : Bool} (entryS : BlocksEntry s padS) (entryT : BlocksEntry t padT) (same : SameBlocks s t)
    (a : BlocksReplay base authA s (blocksPath (inputCount s)) left (execute (blocksPath (inputCount s)) s))
    (b : BlocksReplay base authB t (blocksPath (inputCount t)) right (execute (blocksPath (inputCount t)) t)) :
    left = right := by
  rw [a.observations_eq, b.observations_eq, ← same.count]
  let n := inputCount s
  let startA := execute blocksEnter s
  let startB := execute blocksEnter t
  obtain ⟨regsA, keysA, targetsA, apartA⟩ := serial_start s padS entryS
  obtain ⟨regsB, keysB, targetsB, apartB⟩ := serial_start t padT entryT
  have floor : stackFloor s = stackFloor t := by simp only [stackFloor, same.stack]
  have startCountA : remaining startA = n := regsA.count
  have startCountB : remaining startB = n := regsB.count.trans same.count.symm
  have stable : SameCycle startA startB := ⟨⟨by rw [regsA.pc, regsB.pc, same.pc],
    by rw [regsA.stack, regsB.stack, floor], by rw [regsA.state, regsB.state, same.output],
    by rw [regsA.source, regsB.source, same.input]⟩, startCountA.trans startCountB.symm⟩
  have enter := fragment_public enter_checked same.pc regsA.live regsB.live (by
    rw [enter_observations s entryS.live, enter_observations t entryT.live, same.stack, same.output, same.control, floor])
  have main := loop_public n startA startB padS padT stable startCountA regsA.live regsB.live targetsA targetsB
    keysA keysB (fun i hi => apartA i (by rwa [startCountA] at hi))
    (fun i hi => apartB i (by rw [startCountB] at hi; exact same.count ▸ hi))
  let midA := execute (blockLoop n) startA
  let midB := execute (blockLoop n) startB
  have loopA : LoopResult startA midA padS :=
    block_loop startA n padS startCountA keysA regsA.live targetsA apartA
  have loopB : LoopResult startB midB padT :=
    block_loop startB n padT startCountB keysB regsB.live targetsB (fun i hi => apartB i (by rwa [← same.count]))
  have emptyA : midA.regs.get .rcx = 0#64 := BitVec.eq_of_toNat_eq loopA.count
  have emptyB : midB.regs.get .rcx = 0#64 := BitVec.eq_of_toNat_eq loopB.count
  obtain ⟨zA, finalRegsA, _, liveA⟩ := zero_guard midA loopA.live (by rw [loopA.pc]; exact targetsA.done)
  obtain ⟨zB, finalRegsB, _, liveB⟩ := zero_guard midB loopB.live (by rw [loopB.pc]; exact targetsB.done)
  let finalA := execute zeroGuard midA
  let finalB := execute zeroGuard midB
  have endPC : finalA.rip = finalB.rip := by rw [zA, zB, if_pos emptyA, if_pos emptyB, loopA.pc, loopB.pc, stable.pc]
  have test := fragment_public zero_checked (show midA.rip = midB.rip by rw [loopA.pc, loopB.pc, stable.pc])
    liveA liveB (by rw [zero_data midA, zero_data midB])
  have saveArea : finalA.regs.get .rsp = finalB.regs.get .rsp := by
    rw [finalRegsA, finalRegsB, loopA.sp, loopB.sp, stable.stack]
  have statePtr : finalA.regs.get .rdi = finalB.regs.get .rdi := by
    rw [finalRegsA, finalRegsB, loopA.state, loopB.state, stable.output]
  have returnedA : (execute blocksFinish finalA).ms = none := by
    simpa only [blocksPath, execute_append] using (run_blocks s padS entryS).live
  have returnedB : (execute blocksFinish finalB).ms = none := by
    simpa only [blocksPath, execute_append, ← same.count] using (run_blocks t padT entryT).live
  have finish := fragment_public finish_checked endPC returnedA returnedB
    (by rw [finish_observations finalA liveA, finish_observations finalB liveB, saveArea, statePtr])
  simp only [blocksPath, observations_append, execute_append, enter, main, test, finish,
    finalA, finalB, startA, startB, midA, midB, n]

end Crypto.Poly1305.X86_64
