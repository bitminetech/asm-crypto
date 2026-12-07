import Proofs.SHA512Block.X86RoundsPublicTrace
import Proofs.SHA512Block.X86SchedulePublicTrace

namespace Crypto.SHA512Block.X86_64

open X86 Crypto.Baseline
open Crypto.BlsFpNeg.X86_64 (localAccesses)

private theorem blockObservation_append (a b : List Instr) (s : Cpu) :
    blockObservation (a ++ b) s = blockObservation a s ++ blockObservation b (run a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [List.cons_append, blockObservation, ih, List.foldl_cons, run]

private theorem setupLoadObserved {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (hash : s.regs.get .rdi = t.regs.get .rdi) (n : Nat) (bound : n ≤ 8) :
    blockObservation ((List.range n).map loadHashWord) s = blockObservation ((List.range n).map loadHashWord) t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hs := prefix_load s ls n (by omega)
    have ht := prefix_load t lt n (by omega)
    rw [List.range_succ, List.map_append, blockObservation_append, blockObservation_append, ih (by omega)]
    have nextPC := hs.2.2.2.2.1.trans ((congrArg (· + BitVec.ofNat 64 (4 * n - if n = 0 then 0 else 1)) pc).trans ht.2.2.2.2.1.symm)
    have nextHash := hs.2.2.1.trans (hash.trans ht.2.2.1.symm)
    have addr : digestWordAddress (hashPrefix s n) n = digestWordAddress (hashPrefix t n) n := by
      unfold digestWordAddress hashAddress
      rw [nextHash]
    have observe (u : Cpu) :
        blockObservation [loadHashWord n] u =
          [(u.rip, loadHashWord n, [⟨false, digestWordAddress u n, 8⟩])] := by
      simp [blockObservation, loadHashWord, localAccesses, Crypto.Poly1305.X86_64.localAccesses,
        Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
        digestWordAddress, hashAddress, Ea.addr, Ea.offset]
    change _ ++ blockObservation [loadHashWord n] (hashPrefix s n) =
      _ ++ blockObservation [loadHashWord n] (hashPrefix t n)
    rw [observe, observe, nextPC, addr]

private theorem setupTailObserved {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip) :
    blockObservation roundSetupTail s = blockObservation roundSetupTail t := by
  let table : Instr := ⟨.lea .q .rcx {ripRel := true, disp := 0x3bc#64}, 7⟩
  let clear : Instr := ⟨.bin .xor .d (.reg .rbp) (.reg .rbp), 2⟩
  change [(s.rip, table, []), ((step table s).rip, clear, [])] = [(t.rip, table, []), ((step table t).rip, clear, [])]
  rw [show (step table s).rip = _ from congrArg Cpu.rip (tableAddress_effect s ls),
    show (step table t).rip = _ from congrArg Cpu.rip (tableAddress_effect t lt), pc]

private theorem roundSetupObserved {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (hash : s.regs.get .rdi = t.regs.get .rdi) :
    blockObservation roundSetup s = blockObservation roundSetup t := by
  have countedS := prefix_load s ls 8 (by decide)
  have countedT := prefix_load t lt 8 (by decide)
  have intermediatePC : (hashPrefix s 8).rip = (hashPrefix t 8).rip :=
    countedS.2.2.2.2.1.trans ((congrArg (· + 31#64) pc).trans countedT.2.2.2.2.1.symm)
  rw [roundSetup, blockObservation_append, blockObservation_append, setupLoadObserved ls lt pc hash 8 (by decide)]
  exact congrArg (_ ++ ·) (setupTailObserved countedS.2.1 countedT.2.1 intermediatePC)

set_option maxRecDepth 8192 in
theorem groups_linkedReplayPublic_count {base a b s t} (n : Nat) (bound : n ≤ 10)
    (ps : ∀ i < n, groupPlacement base a (runGroups s i)) (pt : ∀ i < n, groupPlacement base b (runGroups t i))
    (ls : s.ms = none) (lt : t.ms = none) (same : RoundAddressView s t)
    (is : s.regs.get .rbp = 0#64) (it : t.regs.get .rbp = 0#64)
    (cs : canonical s.rip = true) (ct : canonical t.rip = true) :
    ∃ code es, BlockReplay base a s code es (runGroups s n) ∧ BlockReplay base b t code es (runGroups t n) ∧ es.length ≤ n * 528 := by
  induction n with
  | zero => exact ⟨[], [], .nil _, .nil _, Nat.le_refl 0⟩
  | succ n ih =>
    obtain ⟨_, _, priorS, priorT, earlier⟩ := ih (by omega) (fun i hi => ps i (by omega)) (fun i hi => pt i (by omega))
    have vs := runGroups_effect s ls is cs n (by omega)
    have vt := runGroups_effect t lt it ct n (by omega)
    have current : RoundAddressView (runGroups s n) (runGroups t n) := by
      refine ⟨vs.pc.trans ((congrArg (· + if n < 10 then 0#64 else 884#64) same.pc).trans vt.pc.symm), ?_⟩
      intro r hr
      change r ∈ [.rsp, .rbp, .rcx] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact vs.schedule.trans ((same.regs .rsp (by exact List.mem_cons_self)).trans vt.schedule.symm)
      · exact vs.index.trans vt.index.symm
      · have rcx : GPR.rcx ∈ [GPR.rsp, .rbp, .rcx] := by simp
        exact vs.constants.trans ((same.regs .rcx rcx).trans vt.constants.symm)
    obtain ⟨_, _, nextS, nextT, later⟩ := roundGroup_linkedReplayPublic_count (ps n (by omega)) (pt n (by omega)) vs.live vt.live current
    exact ⟨_, _, priorS.append nextS, priorT.append nextT, by simp only [List.length_append]; omega⟩

set_option maxRecDepth 8192 in
theorem groups_linkedReplayPublic {base a b s t} (n : Nat) (bound : n ≤ 10)
    (ps : ∀ i < n, groupPlacement base a (runGroups s i)) (pt : ∀ i < n, groupPlacement base b (runGroups t i))
    (ls : s.ms = none) (lt : t.ms = none) (same : RoundAddressView s t)
    (is : s.regs.get .rbp = 0#64) (it : t.regs.get .rbp = 0#64)
    (cs : canonical s.rip = true) (ct : canonical t.rip = true) :
    ∃ code es, BlockReplay base a s code es (runGroups s n) ∧ BlockReplay base b t code es (runGroups t n) := by
  obtain ⟨code, es, a', b', _⟩ := groups_linkedReplayPublic_count n bound ps pt ls lt same is it cs ct
  exact ⟨code, es, a', b'⟩

private theorem feedObserved {s t : Cpu} (i : Nat) (pc : s.rip = t.rip) (hash : s.regs.get .rdi = t.regs.get .rdi) :
    blockObservation [digestAdd i] s = blockObservation [digestAdd i] t := by
  simp [blockObservation, digestAdd, localAccesses, Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, pc, hash]

set_option maxRecDepth 8192 in
private theorem feedTrace {base a b s t} (n : Nat) (bound : n ≤ 8)
    (ps : ∀ i < n, ParcelPlacement base a (feedForward s i) (digestAdd i))
    (pt : ∀ i < n, ParcelPlacement base b (feedForward t i) (digestAdd i))
    (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip) (hash : s.regs.get .rdi = t.regs.get .rdi) :
    ∃ code es, BlockReplay base a s code es (feedForward s n) ∧ BlockReplay base b t code es (feedForward t n) ∧ es.length = n := by
  induction n with
  | zero => exact ⟨[], [], .nil _, .nil _, rfl⟩
  | succ n ih =>
    obtain ⟨_, _, prevS, prevT, count⟩ := ih (by omega) (fun i hi => ps i (by omega)) (fun i hi => pt i (by omega))
    have nextPC : (feedForward s n).rip = (feedForward t n).rip := by
      rw [feedForward_pc s ls n (by omega), feedForward_pc t lt n (by omega), pc]
    have nextHash : (feedForward s n).regs.get .rdi = (feedForward t n).regs.get .rdi := by
      rw [(feedForward_effect s ls n (by omega)).1, (feedForward_effect t lt n (by omega)).1, hash]
    obtain ⟨_, nextS, nextT⟩ := blockReplay_matched (.next (ps n (by omega)) (.nil _)) (.next (pt n (by omega)) (.nil _))
      (feedObserved n nextPC nextHash)
    exact ⟨_, _, prevS.append nextS, prevT.append nextT, by simp only [List.length_append, count, nextS.event_count, List.length_cons, List.length_nil]⟩

structure CompressionPublicMatch (s t : Cpu) : Prop where
  unpack : PublicUnpackAddresses s t
  hash : s.regs.get .rdi = t.regs.get .rdi

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem compressor_linkedReplayPublic_count {base a b s t} (ps : CompressionPlacement base a s) (pt : CompressionPlacement base b t)
    (is : CompressionInput s) (it : CompressionInput t) (same : CompressionPublicMatch s t) :
    ∃ code es, BlockReplay base a s code es (compressorDigest s) ∧ BlockReplay base b t code es (compressorDigest t) ∧ es.length ≤ 10000 := by
  obtain ⟨_, _, unpackS, unpackT, unpackCount⟩ := unpack_linkedReplayPublic_count is.input it.input same.unpack 16 (by decide) ps.unpack pt.unpack
  have us := unpackRun_effect s is.input 16 (by decide)
  have ut := unpackRun_effect t it.input 16 (by decide)
  have pc := us.pc.trans ((congrArg (· + 20#64) same.unpack.pc).trans ut.pc.symm)
  have stack := us.stack.trans (same.unpack.stack.trans ut.stack.symm)
  have scheduled : PublicScheduleAddresses (unpackRun s 16) (unpackRun t 16) := ⟨pc, stack, us.index.trans ut.index.symm⟩
  have canon : canonical (unpackRun s 16).rip = true := us.pc.symm ▸ is.schedulePC
  obtain ⟨_, _, schedS, schedT, schedCount⟩ := schedule_linkedReplayPublic_count 64 16 (by decide)
    ps.schedule pt.schedule us.ready ut.ready scheduled canon us.index
  have vs := expandedSchedule_view s is
  have vt := expandedSchedule_view t it
  have expandedPC := vs.pc.trans ((congrArg (· + 83#64) pc).trans vt.pc.symm)
  have expandedHash := (vs.hash.trans us.hash).trans (same.hash.trans (vt.hash.trans ut.hash).symm)
  obtain ⟨_, setupS, setupT⟩ := blockReplay_matched ps.setup pt.setup (roundSetupObserved vs.live vt.live expandedPC expandedHash)
  have wS := roundSetup_effect (expandedSchedule s) vs.live
  have wT := roundSetup_effect (expandedSchedule t) vt.live
  have roundPC := wS.pc.trans ((congrArg (· + 40#64) expandedPC).trans wT.pc.symm)
  have roundStack := (wS.stack.trans vs.stack).trans (stack.trans (wT.stack.trans vt.stack).symm)
  have roundTable := wS.table.trans ((congrArg (· + 994#64) expandedPC).trans wT.table.symm)
  have addresses : RoundAddressView (roundsEntry s) (roundsEntry t) := by
    refine ⟨roundPC, ?_⟩
    intro r hr
    change r ∈ [.rsp, .rbp, .rcx] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact roundStack
    · exact wS.counter.trans wT.counter.symm
    · exact roundTable
  have canonS : canonical (roundsEntry s).rip = true := (compressorEntry_pc s is).symm ▸ is.roundPC
  have canonT : canonical (roundsEntry t).rip = true := (compressorEntry_pc t it).symm ▸ it.roundPC
  obtain ⟨_, _, roundsS, roundsT, roundsCount⟩ := groups_linkedReplayPublic_count 10 (by decide) ps.rounds pt.rounds
    wS.awake wT.awake addresses wS.counter wT.counter canonS canonT
  have roundS := runGroups_effect _ wS.awake wS.counter canonS 10 (by decide)
  have roundT := runGroups_effect _ wT.awake wT.counter canonT 10 (by decide)
  have readyPC := roundS.pc.trans ((congrArg (· + 884#64) roundPC).trans roundT.pc.symm)
  have keep := show ∀ i : Fin 8, (groupRound i.val).all (fun op => decide (op.1.destination ≠ .rdi)) = true by decide +kernel
  have keeperS := runGroups_keeps_reg _ wS.awake wS.counter canonS 10 (by decide) .rdi (by decide) keep
  have keeperT := runGroups_keeps_reg _ wT.awake wT.counter canonT 10 (by decide) .rdi (by decide) keep
  have readyHash := (keeperS.trans wS.hashPtr).trans (expandedHash.trans (keeperT.trans wT.hashPtr).symm)
  obtain ⟨_, _, feedS, feedT, feedCount⟩ := feedTrace 8 (by decide) ps.feed pt.feed roundS.live roundT.live readyPC readyHash
  refine ⟨_, _, (((unpackS.append schedS).append setupS).append roundsS).append feedS,
    (((unpackT.append schedT).append setupT).append roundsT).append feedT, ?_⟩
  have setup : roundSetup.length ≤ 32 := by decide +kernel
  simp only [List.length_append, setupS.event_count]
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem compressor_linkedReplayPublic {base a b s t} (ps : CompressionPlacement base a s) (pt : CompressionPlacement base b t)
    (is : CompressionInput s) (it : CompressionInput t) (same : CompressionPublicMatch s t) :
    ∃ code es, BlockReplay base a s code es (compressorDigest s) ∧ BlockReplay base b t code es (compressorDigest t) := by
  obtain ⟨code, es, a', b', _⟩ := compressor_linkedReplayPublic_count ps pt is it same
  exact ⟨code, es, a', b'⟩

end Crypto.SHA512Block.X86_64
