import Proofs.SHA512Block.X86BlockPublicReplay

namespace Crypto.SHA512Block.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (project linear_pc)
open Crypto.BlsFpNeg.X86_64 (localAccesses)

structure PublicScheduleAddresses (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  stack : s.regs.get .rsp = t.regs.get .rsp
  index : s.regs.get .rbp = t.regs.get .rbp

private def stackBases : ScheduleOp → Bool
  | .core (.addIndexed _ base _) _ => decide (base = .rsp)
  | _ => true

private def traceSafe (op : ScheduleOp) : Bool := op.valid && op.keeps .rsp && op.keeps .rbp && stackBases op

private theorem scheduleOp_observed (op : ScheduleOp) {s t : Cpu} (same : PublicScheduleAddresses s t)
    (base : stackBases op = true) :
    (localAccesses s op.instr).getD [] = (localAccesses t op.instr).getD [] := by
  cases op with
  | core r len =>
    cases r with
    | move | rotate => rfl
    | binary k => cases k <;> rfl
    | addIndexed dst reg off =>
      change decide (reg = .rsp) = true at base
      obtain rfl := of_decide_eq_true base
      simp [ScheduleOp.instr, RoundOp.instr, localAccesses, Crypto.Poly1305.X86_64.localAccesses,
        Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
        Ea.addr, Ea.offset, Scale.toVal, same.stack, same.index]
  | shift => rfl
  | load dst distance =>
    simp [ScheduleOp.instr, loadSchedule, scheduleEA, localAccesses, Crypto.Poly1305.X86_64.localAccesses,
        Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
        Ea.addr, Ea.offset, Scale.toVal, same.stack, same.index]
  | save src =>
    simp [ScheduleOp.instr, scheduleEA, localAccesses, Crypto.Poly1305.X86_64.localAccesses,
        Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
        Ea.addr, Ea.offset, Scale.toVal, same.stack, same.index]

set_option maxRecDepth 8192 in
private theorem scheduleOps_observed (ops : List ScheduleOp) {s t : Cpu}
    (ls : s.ms = none) (lt : t.ms = none) (same : PublicScheduleAddresses s t)
    (safe : ops.all traceSafe = true) :
    blockObservation (ops.map ScheduleOp.instr) s = blockObservation (ops.map ScheduleOp.instr) t := by
  induction ops generalizing s t with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at safe
    have actual : ((op.valid = true ∧ op.keeps .rsp = true) ∧ op.keeps .rbp = true) ∧ stackBases op = true := by
      simpa only [traceSafe, Bool.and_eq_true] using safe.1
    have hs := scheduleStep op s ls actual.1.1.1
    have ht := scheduleStep op t lt actual.1.1.1
    have keeps (u : Cpu) (live : u.ms = none) (r : GPR) (kept : op.keeps r = true) :
        (step op.instr u).regs.get r = u.regs.get r := by
      change (project (step op.instr u)).regs.get r = (project u).regs.get r
      rw [(scheduleStep op u live actual.1.1.1).1]
      exact evalKeeps op (project u) r kept
    have next : PublicScheduleAddresses (step op.instr s) (step op.instr t) := by
      refine ⟨?_, ?_, ?_⟩
      · rw [linear_pc (scheduleOpForm op) ls hs.2 (scheduleOpLinear op),
          linear_pc (scheduleOpForm op) lt ht.2 (scheduleOpLinear op), same.pc]
      · exact (keeps s ls .rsp actual.1.1.2).trans (same.stack.trans (keeps t lt .rsp actual.1.1.2).symm)
      · exact (keeps s ls .rbp actual.1.2).trans (same.index.trans (keeps t lt .rbp actual.1.2).symm)
    change (s.rip, op.instr, _) :: _ = (t.rip, op.instr, _) :: _
    exact congrArg₂ List.cons (by rw [same.pc, scheduleOp_observed op same actual.2]) (ih hs.2 ht.2 next safe.2)

set_option maxRecDepth 8192 in
private theorem wordObserved {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (same : PublicScheduleAddresses s t) :
    blockObservation scheduleWordCode s = blockObservation scheduleWordCode t := by
  have checked : (lateOps ++ earlyOps ++ writeOps).map ScheduleOp.instr = scheduleWordCode := by decide +kernel
  rw [← checked]
  exact scheduleOps_observed _ ls lt same (by decide +kernel)

set_option maxRecDepth 8192 in
theorem schedule_linkedReplayPublic_count {base a b s t} (n i : Nat) (bound : i + n ≤ 80)
    (ps : SchedulePlacement base a n s) (pt : SchedulePlacement base b n t)
    (ls : s.ms = none) (lt : t.ms = none) (same : PublicScheduleAddresses s t)
    (canon : canonical s.rip = true) (index : s.regs.get .rbp = BitVec.ofNat 64 i) :
    ∃ code es, BlockReplay base a s code es (extendScheduleRun n s) ∧
      BlockReplay base b t code es (extendScheduleRun n t) ∧ es.length ≤ n * 64 := by
  induction n generalizing s t i with
  | zero => exact ⟨[], [], .nil _, .nil _, Nat.le_refl 0⟩
  | succ n ih =>
    cases ps with
    | more wordS latchS restS =>
      cases pt with
      | more wordT latchT restT =>
        obtain ⟨_, bodyS, bodyT⟩ := blockReplay_matched wordS wordT (wordObserved ls lt same)
        have ws := scheduleWordControl s ls
        have wt := scheduleWordControl t lt
        have backS : canonical ((run scheduleWordCode s).rip + 9#64 + (-83#64)) = true := by
          rw [ws.1, BitVec.add_assoc, BitVec.add_assoc]
          simpa using canon
        have backT : canonical ((run scheduleWordCode t).rip + 9#64 + (-83#64)) = true := by
          rw [wt.1, ← same.pc, BitVec.add_assoc, BitVec.add_assoc]
          simpa using canon
        have afterS := (scheduleWord_effect s ls).2
        have afterT := (scheduleWord_effect t lt).2
        have latchPC := ws.1.trans ((congrArg (· + 74#64) same.pc).trans wt.1.symm)
        have latchSView := indexLatch_effect _ afterS 80#64 (-83#64) backS
        have latchTView := indexLatch_effect _ afterT 80#64 (-83#64) backT
        have registers : (run scheduleWordCode s).regs.get .rbp = (run scheduleWordCode t).regs.get .rbp :=
          ws.2.2.1.trans (same.index.trans wt.2.2.1.symm)
        obtain ⟨_, nextS, nextT⟩ := blockReplay_matched latchS latchT (indexLatch_observed 80#64 (-83#64) afterS afterT latchPC)
        let jumpS := run scheduleLatch (run scheduleWordCode s)
        let jumpT := run scheduleLatch (run scheduleWordCode t)
        have nextPC : jumpS.rip = jumpT.rip := by
          change (run (indexLatch 80#64 (-83#64)) (run scheduleWordCode s)).rip =
            (run (indexLatch 80#64 (-83#64)) (run scheduleWordCode t)).rip
          rw [latchSView.2.2.2, latchTView.2.2.2, latchPC, registers]
        have afterIndex : jumpS.regs.get .rbp = BitVec.ofNat 64 (i + 1) := by
          change (run (indexLatch 80#64 (-83#64)) (run scheduleWordCode s)).regs.get .rbp = _
          rw [latchSView.1, Regs.get_set_same, ws.2.2.1, index, BitVec.ofNat_add]
        have nextView : PublicScheduleAddresses jumpS jumpT := by
          refine ⟨nextPC, ?_, ?_⟩
          · change (run (indexLatch 80#64 (-83#64)) (run scheduleWordCode s)).regs.get .rsp =
              (run (indexLatch 80#64 (-83#64)) (run scheduleWordCode t)).regs.get .rsp
            rw [latchSView.1, latchTView.1, Regs.get_set_ne _ _ _ _ (by decide : GPR.rbp ≠ .rsp),
              Regs.get_set_ne _ _ _ _ (by decide : GPR.rbp ≠ .rsp), ws.2.1, wt.2.1, same.stack]
          · change (run (indexLatch 80#64 (-83#64)) (run scheduleWordCode s)).regs.get .rbp =
              (run (indexLatch 80#64 (-83#64)) (run scheduleWordCode t)).regs.get .rbp
            rw [latchSView.1, latchTView.1, Regs.get_set_same, Regs.get_set_same, registers]
        have cycleCount : scheduleWordCode.length + scheduleLatch.length ≤ 64 := by decide +kernel
        cases n with
        | zero => exact ⟨_, _, bodyS.append nextS, bodyT.append nextT,
            by simpa only [List.length_append, bodyS.event_count, nextS.event_count] using cycleCount⟩
        | succ n =>
          have small : BitVec.ofNat 64 (i + 1) < 80#64 := by
            rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            change i + 1 < 80
            omega
          have canonicalNext : canonical jumpS.rip = true := by
            change canonical (run (indexLatch 80#64 (-83#64)) (run scheduleWordCode s)).rip = true
            rw [latchSView.2.2.2, ws.2.2.1, index, ← BitVec.ofNat_add, if_pos small]
            exact backS
          obtain ⟨_, _, endS, endT, tailCount⟩ := ih (i + 1) (by omega) restS restT
            latchSView.2.2.1 latchTView.2.2.1 nextView canonicalNext afterIndex
          exact ⟨_, _, (bodyS.append nextS).append endS, (bodyT.append nextT).append endT,
            by simp only [List.length_append, bodyS.event_count, nextS.event_count]; omega⟩

set_option maxRecDepth 8192 in
theorem schedule_linkedReplayPublic {base a b s t} (n i : Nat) (bound : i + n ≤ 80)
    (ps : SchedulePlacement base a n s) (pt : SchedulePlacement base b n t)
    (ls : s.ms = none) (lt : t.ms = none) (same : PublicScheduleAddresses s t)
    (canon : canonical s.rip = true) (index : s.regs.get .rbp = BitVec.ofNat 64 i) :
    ∃ code es, BlockReplay base a s code es (extendScheduleRun n s) ∧
      BlockReplay base b t code es (extendScheduleRun n t) := by
  obtain ⟨code, es, a', b', _⟩ := schedule_linkedReplayPublic_count n i bound ps pt ls lt same canon index
  exact ⟨code, es, a', b'⟩

private def scheduleAccess (s : Cpu) : ScheduleOp → List Crypto.ARM64.Imported.DataAccess
  | .load _ distance => [⟨false, scheduleCursor s - distance, 8⟩]
  | .core (.addIndexed _ _ off) _ => [⟨false, scheduleCursor s + off, 8⟩]
  | .save _ => [⟨true, scheduleCursor s, 8⟩]
  | _ => []

private theorem scheduleOp_access (s : Cpu) (op : ScheduleOp) (base : stackBases op = true) :
    (localAccesses s op.instr).getD [] = scheduleAccess s op := by
  cases op with
  | core r len =>
    cases r with
    | move | rotate => rfl
    | binary k => cases k <;> rfl
    | addIndexed dst reg off =>
      change decide (reg = .rsp) = true at base
      obtain rfl := of_decide_eq_true base
      simp [scheduleAccess, scheduleCursor, scheduleEA, ScheduleOp.instr, RoundOp.instr,
        localAccesses, Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
        Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Scale.toVal, BitVec.add_assoc]
  | shift => rfl
  | load dst distance =>
    simp [scheduleAccess, scheduleCursor, ScheduleOp.instr, loadSchedule, scheduleEA, localAccesses,
      Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Scale.toVal, BitVec.sub_eq_add_neg]
  | save src => rfl

set_option maxRecDepth 8192 in
private theorem scheduleOps_access (s : Cpu) (live : s.ms = none) (ops : List ScheduleOp)
    (safe : ops.all traceSafe = true) :
    (blockObservation (ops.map ScheduleOp.instr) s).flatMap (fun e => e.2.2) = ops.flatMap (scheduleAccess s) := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at safe
    have actual : ((op.valid = true ∧ op.keeps .rsp = true) ∧ op.keeps .rbp = true) ∧ stackBases op = true := by
      simpa only [traceSafe, Bool.and_eq_true] using safe.1
    let next := step op.instr s
    have now := scheduleStep op s live actual.1.1.1
    have keep (r : GPR) (held : op.keeps r = true) : next.regs.get r = s.regs.get r := by
      change (project (step op.instr s)).regs.get r = (project s).regs.get r
      rw [now.1]
      exact evalKeeps op (project s) r held
    have same : scheduleCursor next = scheduleCursor s := by
      rw [scheduleCursor_eq, scheduleCursor_eq, keep _ actual.1.1.2, keep _ actual.1.2]
    have addresses : scheduleAccess next = scheduleAccess s := by
      funext x
      cases x with
      | core r len => cases r <;> simp [scheduleAccess, same]
      | load | shift | save => simp [scheduleAccess, same]
    change (localAccesses s op.instr).getD [] ++
      (blockObservation (rest.map ScheduleOp.instr) next).flatMap (fun e => e.2.2) = _
    rw [scheduleOp_access s op actual.2, ih next now.2 safe.2, addresses, List.flatMap_cons]

set_option maxRecDepth 8192 in
theorem scheduleWord_access (s : Cpu) (live : s.ms = none) :
    (blockObservation scheduleWordCode s).flatMap (fun e => e.2.2) =
      [⟨false, scheduleCursor s - 16#64, 8⟩, ⟨false, scheduleCursor s - 120#64, 8⟩,
        ⟨false, scheduleCursor s - 56#64, 8⟩, ⟨false, scheduleCursor s - 128#64, 8⟩,
        ⟨true, scheduleCursor s, 8⟩] := by
  have checked : (lateOps ++ earlyOps ++ writeOps).map ScheduleOp.instr = scheduleWordCode := by decide +kernel
  rw [← checked, scheduleOps_access s live _ (by decide +kernel)]
  simp only [lateOps, earlyOps, writeOps, sigmaOps, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, scheduleAccess, List.append_nil, List.nil_append, List.cons_append, BitVec.sub_eq_add_neg]

end Crypto.SHA512Block.X86_64
