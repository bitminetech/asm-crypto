import Proofs.SHA512Blocks.X86OrdinaryUpdateTrace
import Proofs.SHA512Block.X86SeedUpdatePublicTrace

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86 Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.SHA512Block.X86_64
open Crypto.X86_64 (Event)
open Crypto.SHA512CallerRebindImage.X86_64 (update)

private theorem test_observed {s t : Cpu} (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none) :
    blockObservation updateCopyTest s = blockObservation updateCopyTest t := by
  let test : Instr := ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩
  have after (u : Cpu) (live : u.ms = none) : (step test u).rip = u.rip + 3#64 := by
    simp [test, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.setRip, Cpu.setFlags]
  change [(s.rip, test, []), ((step test s).rip, _, [])] =
    [(t.rip, test, []), ((step test t).rip, _, [])]
  rw [after s ls, after t lt, pc]

structure SeedCopyPublicMatch (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  source : s.regs.get .rbp = t.regs.get .rbp
  dest : s.regs.get .rdi = t.regs.get .rdi

set_option maxRecDepth 8192 in
theorem copyPrefix_linkedReplayPublic_count {base a b s t}
    (total : Nat) (ps : TailCopyPlacement base a s total) (pt : TailCopyPlacement base b t total)
    (is : TailCopyInput s total) (it : TailCopyInput t total) (same : SeedCopyPublicMatch s t)
    (n : Nat) (bound : n ≤ total) :
    ∃ code es, MachineSeedReplay seedDecode update base a s code es (seedCopyPrefix s n) ∧
      MachineSeedReplay seedDecode update base b t code es (seedCopyPrefix t n) ∧ es.length ≤ n * 16 := by
  induction n with
  | zero => exact ⟨[], [], .nil _, .nil _, Nat.le_refl 0⟩
  | succ n ih =>
    obtain ⟨_, _, prevS, prevT, priorCount⟩ := ih (by omega)
    let u := seedCopyPrefix s n
    let v := seedCopyPrefix t n
    have us := tailCopyPrefix_effect s is n (by omega)
    have vt := tailCopyPrefix_effect t it n (by omega)
    have pc := us.pc.trans (same.pc.trans vt.pc.symm)
    obtain ⟨testEvents, testS, testT⟩ := seedReplay_matched
      (ps.guard n (by omega)) (pt.guard n (by omega)) (test_observed pc us.live vt.live)
    have cu := copyTest_effect u us.live (by rw [us.pc]; exact is.exit)
    have cv := copyTest_effect v vt.live (by rw [vt.pc]; exact it.exit)
    have click : (copyTested u).rip = (copyTested v).rip := by rw [cu.pc, cv.pc, pc, us.left, vt.left]
    have source : (copyTested u).regs.get .rbp = (copyTested v).regs.get .rbp := by
      rw [cu.registers, cv.registers, us.source, vt.source, same.source]
    have dest : (copyTested u).regs.get .rdi = (copyTested v).regs.get .rdi := by
      rw [cu.registers, cv.registers, us.dest, vt.dest, same.dest]
    obtain ⟨copyEvents, copyS, copyT⟩ := seedReplay_matched
      (ps.data n (by omega)) (pt.data n (by omega))
      (updateCopy_observedMatch cu.live cv.live click source dest)
    have exitPC : (copyDataMoved u).rip = (copyDataMoved v).rip :=
      (updateCopy_effect (copyTested u) cu.live).pc.trans
        ((congrArg (· + 15#64) click).trans (updateCopy_effect (copyTested v) cv.live).pc.symm)
    have jumpObserved : blockObservation [updateCopyJump] (copyDataMoved u) =
        blockObservation [updateCopyJump] (copyDataMoved v) := by
      change [((copyDataMoved u).rip, updateCopyJump, [])] = [((copyDataMoved v).rip, updateCopyJump, [])]
      rw [exitPC]
    obtain ⟨jumpEvents, jumpS, jumpT⟩ := seedReplay_matched (ps.back n (by omega)) (pt.back n (by omega)) jumpObserved
    refine ⟨_, _, seedReplay_append prevS (seedReplay_append testS (seedReplay_append copyS jumpS)),
      seedReplay_append prevT (seedReplay_append testT (seedReplay_append copyT jumpT)), ?_⟩
    have cycleCount : testEvents.length + copyEvents.length + jumpEvents.length ≤ 16 := by
      rw [testS.event_count, copyS.event_count, jumpS.event_count]
      decide +kernel
    simp only [List.length_append]
    omega

set_option maxRecDepth 8192 in
theorem copyPrefix_linkedReplayPublic {base a b s t}
    (total : Nat) (ps : TailCopyPlacement base a s total) (pt : TailCopyPlacement base b t total)
    (is : TailCopyInput s total) (it : TailCopyInput t total) (same : SeedCopyPublicMatch s t)
    (n : Nat) (bound : n ≤ total) :
    ∃ code es, MachineSeedReplay seedDecode update base a s code es (seedCopyPrefix s n) ∧
      MachineSeedReplay seedDecode update base b t code es (seedCopyPrefix t n) := by
  obtain ⟨code, es, a', b', _⟩ := copyPrefix_linkedReplayPublic_count total ps pt is it same n bound
  exact ⟨code, es, a', b'⟩

theorem copyDone_linkedReplayPublic_count {base a b s t}
    (total : Nat) (ps : TailCopyPlacement base a s total) (pt : TailCopyPlacement base b t total)
    (is : TailCopyInput s total) (it : TailCopyInput t total) (same : SeedCopyPublicMatch s t) :
    ∃ code es, MachineSeedReplay seedDecode update base a s code es (copyTested (seedCopyPrefix s total)) ∧
      MachineSeedReplay seedDecode update base b t code es (copyTested (seedCopyPrefix t total)) ∧ es.length ≤ total * 16 + 16 := by
  obtain ⟨_, _, bodyS, bodyT, bodyCount⟩ := copyPrefix_linkedReplayPublic_count total ps pt is it same total (by omega)
  have us := tailCopyPrefix_effect s is total (by omega)
  have vt := tailCopyPrefix_effect t it total (by omega)
  have pc := us.pc.trans (same.pc.trans vt.pc.symm)
  obtain ⟨testEvents, testS, testT⟩ := seedReplay_matched (ps.guard total (by omega)) (pt.guard total (by omega))
    (test_observed pc us.live vt.live)
  refine ⟨_, _, seedReplay_append bodyS testS, seedReplay_append bodyT testT, ?_⟩
  have lastCount : testEvents.length ≤ 16 := by rw [testS.event_count]; decide +kernel
  simp only [List.length_append]
  omega

private def copyArgsEvents (pc : Val) : List Event :=
  [(pc, updateCopyArgsCode[0]!, []), (pc + 3#64, updateCopyArgsCode[1]!, []),
    (pc + 7#64, updateCopyArgsCode[2]!, [])]

private theorem copyArgs_observed (s : Cpu) (live : s.ms = none) :
    blockObservation updateCopyArgsCode s = copyArgsEvents s.rip := by
  simp (config := {decide := true}) [Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    blockObservation, updateCopyArgsCode, copyArgsEvents, step, Cpu.stopped, live, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setFlags, Cpu.setReg, BitVec.add_assoc]


private theorem matchingTailStack {base s m extent auth} (caller : CallerEntry base s m extent auth) :
    (tailCopied (afterBlocks (updateEntry s)) (tailLength m)).regs.get .rsp = s.regs.get .rsp - 328#64 := by
  let before := afterBlocks (updateEntry s)
  let start := tailCopyStart before
  let n := tailLength m
  have setup := ordinaryTailSetup caller
  have part := tailCopyPrefix_effect start setup.input n (Nat.le_refl _)
  have tested := copyTest_effect (seedCopyPrefix start n) part.live (by rw [part.pc]; exact setup.input.exit)
  exact (congrArg (·.get .rsp) tested.registers).trans (part.stack.trans setup.stack)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem ordinaryTailMatched {base s t m n extentS extentT a b}
    (left : CallerEntry base s m extentS a) (right : CallerEntry base t n extentT b)
    (stack : s.regs.get .rsp = t.regs.get .rsp)
    (input : s.regs.get .rdi = t.regs.get .rdi) (offset : m.offset = n.offset)
    (size : m.bytes.size = n.bytes.size) :
    ∃ events,
      LinkedReplay base (logicalAuthority base s m extentS) (afterBlocks (updateEntry s)) events
        (tailReturned (afterBlocks (updateEntry s)) (tailLength m)) ∧
      LinkedReplay base (logicalAuthority base t n extentT) (afterBlocks (updateEntry t)) events
        (tailReturned (afterBlocks (updateEntry t)) (tailLength n)) ∧ events.length ≤ 2088 := by
  let beginS := afterBlocks (updateEntry s)
  let beginT := afterBlocks (updateEntry t)
  let startS := tailCopyStart beginS
  let startT := tailCopyStart beginT
  let rest := tailLength m
  have extent : rest = tailLength n := congrArg (· % 128) size
  have entryS := ordinaryTailEntry left
  have entryT := ordinaryTailEntry right
  have setupS := ordinaryTailSetup left
  have setupT := ordinaryTailSetup right
  have loopS := ordinaryTailLoop left
  have loopT := ordinaryTailLoop right
  obtain ⟨_, argsS, argsT, nArgs⟩ := matchedFragment (updateFetch base) setupS.args setupT.args
    ((copyArgs_observed beginS entryS.live).trans
      ((congrArg copyArgsEvents (entryS.pc.trans entryT.pc.symm)).trans (copyArgs_observed beginT entryT.live).symm))
  have samePC := setupS.pc.trans setupT.pc.symm
  have sameIn := setupS.source.trans ((congrArg₂ (· + ·) input
    (congrArg (BitVec.ofNat 64) (congrArg₂ (· + ·) offset (congrArg (fun q : Nat => 128 * (q / 128)) size)))).trans
      setupT.source.symm)
  have sameOut := setupS.destination.trans ((congrArg (fun p : Val => p - 192#64) stack).trans setupT.destination.symm)
  have rightPlacement : TailCopyPlacement (base + 176#64) (logicalAuthority base t n extentT) startT rest :=
    extent.symm ▸ loopT.placement
  have rightInput : TailCopyInput startT rest := extent.symm ▸ setupT.input
  obtain ⟨_, _, copiedS, copiedT, nCopy⟩ := copyDone_linkedReplayPublic_count rest loopS.placement rightPlacement
    setupS.input rightInput ⟨samePC, sameIn, sameOut⟩
  have outT : copyTested (seedCopyPrefix startT rest) = tailCopied beginT (tailLength n) :=
    congrArg (fun k => copyTested (seedCopyPrefix startT k)) extent
  have one := LinkedReplay.fromScalar (updateFetch base) copiedS
  have two := LinkedReplay.fromScalar (updateFetch base) copiedT
  have sameStack := (matchingTailStack left).trans
    ((congrArg (fun p : Val => p - 328#64) stack).trans (matchingTailStack right).symm)
  obtain ⟨_, leaveS, leaveT, nLeave⟩ := matchedFragment (updateFetch base) (ordinaryUpdatePlacement left)
    (ordinaryUpdatePlacement right) (updateReturn_observed (loopS.pc.trans loopT.pc.symm) sameStack loopS.live loopT.live)
  refine ⟨_, (argsS.append one).append leaveS, (argsT.append (outT ▸ two)).append leaveT, ?_⟩
  have fit : rest < 128 := Nat.mod_lt _ (by decide)
  have argsBound : updateCopyArgsCode.length ≤ 4 := by decide +kernel
  have leaveBound : updateRestoreCode.length ≤ 16 := by decide +kernel
  simp only [List.length_append, nArgs, nLeave]
  omega

set_option maxRecDepth 16384 in
theorem ordinaryUpdateMatched {base s t m n extentS extentT a b}
    (left : CallerEntry base s m extentS a) (right : CallerEntry base t n extentT b)
    (stack : s.regs.get .rsp = t.regs.get .rsp)
    (input : s.regs.get .rdi = t.regs.get .rdi) (offset : m.offset = n.offset)
    (size : m.bytes.size = n.bytes.size) :
    ∃ events,
      LinkedReplay base (logicalAuthority base s m extentS) s events
        (tailReturned (afterBlocks (updateEntry s)) (tailLength m)) ∧
      LinkedReplay base (logicalAuthority base t n extentT) t events
        (tailReturned (afterBlocks (updateEntry t)) (tailLength n)) ∧
      events.length ≤ 10008 * (m.bytes.size / 128) + 2352 := by
  obtain ⟨front, frontS, frontT, frontBound⟩ := ordinaryUpdateFrontMatched left right stack input
  obtain ⟨full, fullS, fullT, fullBound⟩ := ordinaryBlocksMatched left right stack input offset size
  obtain ⟨tail, tailS, tailT, tailBound⟩ := ordinaryTailMatched left right stack input offset size
  refine ⟨(front ++ full) ++ tail, (frontS.append fullS).append tailS,
    (frontT.append fullT).append tailT, ?_⟩
  simp only [List.length_append]
  omega

end Crypto.SHA512Blocks.X86_64.Caller
