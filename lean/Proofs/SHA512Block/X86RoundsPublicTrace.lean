import Proofs.SHA512Block.X86BlockPublicReplay
import Proofs.SHA512Block.X86RoundLoop

namespace Crypto.SHA512Block.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (project Event)
open Crypto.BlsFpNeg.X86_64 (localAccesses)

local instance : LawfulBEq GPR where
  eq_of_beq := by intro a b h; cases a <;> cases b <;> first | rfl | cases h
  rfl := by intro a; cases a <;> rfl

private def roundAddressRegisters : List GPR := [.rsp, .rbp, .rcx]

structure RoundAddressView (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  regs : ∀ r ∈ roundAddressRegisters, s.regs.get r = t.regs.get r

private def RoundOp.addressRegisters : RoundOp → List GPR
  | .addIndexed _ base _ => [base, .rbp]
  | _ => []

private def RoundOp.traceSafe (op : RoundOp) : Bool :=
  op.supported && !roundAddressRegisters.contains op.destination &&
    op.addressRegisters.all roundAddressRegisters.contains

private theorem roundStepObserved (op : RoundOp) (width : Nat) {s t : Cpu} (same : RoundAddressView s t)
    (used : op.addressRegisters.all roundAddressRegisters.contains = true) :
    (localAccesses s ⟨op.instr, width⟩).getD [] = (localAccesses t ⟨op.instr, width⟩).getD [] := by
  cases op with
  | move dst src => rfl
  | rotate dst n => rfl
  | binary op dst src => cases op <;> rfl
  | addIndexed dst base disp =>
    have present : base ∈ roundAddressRegisters :=
      List.contains_iff_mem.mp (List.all_eq_true.mp used base (by simp [RoundOp.addressRegisters]))
    have address := same.regs base present
    have index := same.regs .rbp (by decide)
    simp [localAccesses, Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, RoundOp.instr, Ea.addr, Ea.offset,
      Scale.toVal, address, index]

private theorem roundPointerKept (op : RoundOp) (width : Nat) (s : Cpu) (live : s.ms = none)
    (safe : op.supported = true) (r : GPR) (kept : op.destination ≠ r) :
    (step ⟨op.instr, width⟩ s).regs.get r = s.regs.get r := by
  change (project (step ⟨op.instr, width⟩ s)).regs.get r = (project s).regs.get r
  rw [(round_step op s width live safe).1]
  exact eval_register op (project s) r kept

set_option maxRecDepth 8192 in
private theorem roundCode_observed (ops : List (RoundOp × Nat)) {s t : Cpu}
    (ls : s.ms = none) (lt : t.ms = none) (same : RoundAddressView s t)
    (safe : ops.all (fun p => p.1.traceSafe) = true) :
    blockObservation (instructions ops) s = blockObservation (instructions ops) t := by
  induction ops generalizing s t with
  | nil => rfl
  | cons pair tail ih =>
    obtain ⟨op, width⟩ := pair
    simp only [List.all_cons, Bool.and_eq_true] at safe
    have facts : (op.supported = true ∧ (!roundAddressRegisters.contains op.destination) = true) ∧
        op.addressRegisters.all roundAddressRegisters.contains = true := by
      simpa only [RoundOp.traceSafe, Bool.and_eq_true] using safe.1
    have next : RoundAddressView (step ⟨op.instr, width⟩ s) (step ⟨op.instr, width⟩ t) := by
      constructor
      · rw [round_step_pc op width s ls facts.1.1, round_step_pc op width t lt facts.1.1, same.pc]
      · intro r member
        have untouched : op.destination ≠ r := by
          intro h
          have present : roundAddressRegisters.contains op.destination = true :=
            List.contains_iff_mem.mpr (h.symm ▸ member)
          have impossible := facts.1.2
          rw [present] at impossible
          cases impossible
        rw [roundPointerKept op width s ls facts.1.1 r untouched, roundPointerKept op width t lt facts.1.1 r untouched]
        exact same.regs r member
    have rest := ih (round_step op s width ls facts.1.1).2 (round_step op t width lt facts.1.1).2 next safe.2
    change (s.rip, (⟨op.instr, width⟩ : Instr), _) :: _ = (t.rip, (⟨op.instr, width⟩ : Instr), _) :: _
    exact congrArg₂ List.cons (by rw [same.pc, roundStepObserved op width same facts.2]) rest

set_option maxRecDepth 8192 in
private theorem eightRoundsTrace {base a b s t} (n : Nat) (bound : n ≤ 8)
    (ps : groupPlacement base a s) (pt : groupPlacement base b t)
    (ls : s.ms = none) (lt : t.ms = none) (same : RoundAddressView s t) :
    ∃ code es, BlockReplay base a s code es (eightRoundRun s n) ∧
      BlockReplay base b t code es (eightRoundRun t n) ∧ es.length ≤ n * 64 := by
  induction n with
  | zero => exact ⟨[], [], .nil _, .nil _, Nat.le_refl 0⟩
  | succ n ih =>
    obtain ⟨_, _, frontS, frontT, frontCount⟩ := ih (by omega)
    let i : Fin 8 := ⟨n, by omega⟩
    have vs := eightRoundRun_effect s ls i.val (by omega)
    have vt := eightRoundRun_effect t lt i.val (by omega)
    have pc : (eightRoundRun s i.val).rip = (eightRoundRun t i.val).rip := by
      rw [eightRoundRun_pc s i.val ls (by omega), eightRoundRun_pc t i.val lt (by omega), same.pc]
    have next : RoundAddressView (eightRoundRun s i.val) (eightRoundRun t i.val) := by
      refine ⟨pc, ?_⟩
      intro r h
      simp only [roundAddressRegisters, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact vs.2.2.2.1.trans ((same.regs .rsp (by decide)).trans vt.2.2.2.1.symm)
      · exact vs.2.2.2.2.2.trans ((same.regs .rbp (by decide)).trans vt.2.2.2.2.2.symm)
      · exact vs.2.2.2.2.1.trans ((same.regs .rcx (by decide)).trans vt.2.2.2.2.1.symm)
    have safe : ∀ i : Fin 8, ((groupRound i.val).all fun p => p.1.traceSafe) = true := by decide +kernel
    obtain ⟨_, lastS, lastT⟩ := blockReplay_matched (ps.1 i) (pt.1 i)
      (roundCode_observed (groupRound i.val) vs.2.1 vt.2.1 next (safe i))
    refine ⟨_, _, frontS.append lastS, frontT.append lastT, ?_⟩
    have limit : ∀ j : Fin 8, (instructions (groupRound j.val)).length ≤ 64 := by decide +kernel
    have lastCount := limit i
    simp only [List.length_append, lastS.event_count]
    omega

private theorem groupLatch_observed {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip) :
    blockObservation groupLatch s = blockObservation groupLatch t := by
  let inc : Instr := ⟨.bin .add .q (.reg .rbp) (.imm 8#64), 4⟩
  let cmp : Instr := ⟨.bin .cmp .q (.reg .rbp) (.imm 80#64), 4⟩
  have positions (u : Cpu) (live : u.ms = none) :
      (step inc u).rip = u.rip + 4#64 ∧ (step cmp (step inc u)).rip = u.rip + 8#64 := by
    have ready : (step inc u).rip = u.rip + 4#64 ∧ (step inc u).ms = none := by
      simp [inc, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
        Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView_q, Value.trunc_q]
    refine ⟨ready.1, ?_⟩
    have compare (v : Cpu) (safe : v.ms = none) : (step cmp v).rip = v.rip + 4#64 := by
      simp [cmp, step, Cpu.stopped, safe, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.setRip, Cpu.setFlags]
    rw [compare _ ready.2, ready.1, BitVec.add_assoc]
    rfl
  have hs := positions s ls
  have ht := positions t lt
  change [(s.rip, inc, []), ((step inc s).rip, cmp, []), ((step cmp (step inc s)).rip, _, [])] =
      [(t.rip, inc, []), ((step inc t).rip, cmp, []), ((step cmp (step inc t)).rip, _, [])]
  rw [hs.1, hs.2, ht.1, ht.2, pc]

set_option maxRecDepth 8192 in
theorem roundGroup_linkedReplayPublic_count {base a b s t}
    (ps : groupPlacement base a s) (pt : groupPlacement base b t)
    (ls : s.ms = none) (lt : t.ms = none) (same : RoundAddressView s t) :
    ∃ code es, BlockReplay base a s code es (run groupLatch (eightRoundRun s 8)) ∧
      BlockReplay base b t code es (run groupLatch (eightRoundRun t 8)) ∧ es.length ≤ 528 := by
  obtain ⟨_, _, roundsS, roundsT, roundCount⟩ := eightRoundsTrace 8 (by decide) ps pt ls lt same
  have tailS := eightRoundRun_effect s ls 8 (by decide)
  have tailT := eightRoundRun_effect t lt 8 (by decide)
  have branchPC := (eightRoundRun_latch s ls).trans ((congrArg (· + 870#64) same.pc).trans (eightRoundRun_latch t lt).symm)
  obtain ⟨_, branchS, branchT⟩ := blockReplay_matched ps.2 pt.2 (groupLatch_observed tailS.2.1 tailT.2.1 branchPC)
  refine ⟨_, _, roundsS.append branchS, roundsT.append branchT, ?_⟩
  have latch : groupLatch.length ≤ 16 := by decide +kernel
  simp only [List.length_append, branchS.event_count]
  omega

set_option maxRecDepth 8192 in
theorem roundGroup_linkedReplayPublic {base a b s t}
    (ps : groupPlacement base a s) (pt : groupPlacement base b t)
    (ls : s.ms = none) (lt : t.ms = none) (same : RoundAddressView s t) :
    ∃ code es, BlockReplay base a s code es (run groupLatch (eightRoundRun s 8)) ∧
      BlockReplay base b t code es (run groupLatch (eightRoundRun t 8)) := by
  obtain ⟨code, es, a', b', _⟩ := roundGroup_linkedReplayPublic_count ps pt ls lt same
  exact ⟨code, es, a', b'⟩

private def roundRead (regs : Regs) : RoundOp → List Crypto.ARM64.Imported.DataAccess
  | .addIndexed _ b disp => [⟨false, regs.get b + regs.get .rbp * 8#64 + disp, 8⟩]
  | _ => []

private theorem roundStep_access (s : Cpu) (op : RoundOp) (width : Nat) :
    (localAccesses s ⟨op.instr, width⟩).getD [] = roundRead s.regs op := by
  cases op with
  | move | rotate => rfl
  | binary k => cases k <;> rfl
  | addIndexed dst reg off =>
    simp [roundRead, RoundOp.instr, localAccesses, Crypto.Poly1305.X86_64.localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      Ea.addr, Ea.offset, Scale.toVal, BitVec.add_assoc]

set_option maxRecDepth 8192 in
private theorem roundCode_access (ops : List (RoundOp × Nat)) (s : Cpu) (live : s.ms = none)
    (safe : ops.all (fun p => p.1.traceSafe) = true) :
    (blockObservation (instructions ops) s).flatMap (fun e => e.2.2) = ops.flatMap (fun p => roundRead s.regs p.1) := by
  induction ops generalizing s with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨op, width⟩ := pair
    simp only [List.all_cons, Bool.and_eq_true] at safe
    have form : (op.supported = true ∧ (!roundAddressRegisters.contains op.destination) = true) ∧
        op.addressRegisters.all roundAddressRegisters.contains = true := by
      simpa only [RoundOp.traceSafe, Bool.and_eq_true] using safe.1
    let next := step ⟨op.instr, width⟩ s
    have kept (r : GPR) (member : r ∈ roundAddressRegisters) :
        next.regs.get r = s.regs.get r := by
      apply roundPointerKept op width s live form.1.1 r
      intro h
      have present : roundAddressRegisters.contains op.destination = true :=
        List.contains_iff_mem.mpr (h.symm ▸ member)
      have impossible := form.1.2
      rw [present] at impossible
      cases impossible
    have identical : rest.flatMap (fun p => roundRead next.regs p.1) = rest.flatMap (fun p => roundRead s.regs p.1) := by
      apply List.flatMap_congr
      intro pair member
      have each := List.all_eq_true.mp safe.2 pair member
      have used : pair.1.addressRegisters.all roundAddressRegisters.contains = true := by
        simpa only [RoundOp.traceSafe, Bool.and_eq_true] using (Bool.and_eq_true_iff.mp each).2
      obtain ⟨x, size⟩ := pair
      cases x with
      | move | rotate | binary => rfl
      | addIndexed dst base disp =>
        have present : base ∈ roundAddressRegisters := List.contains_iff_mem.mp
          (List.all_eq_true.mp used base (by simp [RoundOp.addressRegisters]))
        simp only [roundRead, kept base present, kept .rbp (by decide)]
    change (localAccesses s ⟨op.instr, width⟩).getD [] ++
      (blockObservation (instructions rest) next).flatMap (fun e => e.2.2) = _
    rw [roundStep_access, ih next (round_step op s width live form.1.1).2 safe.2, identical, List.flatMap_cons]

set_option maxRecDepth 8192 in
theorem groupRound_access (s : Cpu) (live : s.ms = none) (n : Fin 8) :
    (blockObservation (instructions (groupRound n.val)) s).flatMap (fun e => e.2.2) =
      [⟨false, s.regs.get .rcx + s.regs.get .rbp * 8#64 + BitVec.ofNat 64 (8 * n.val), 8⟩,
        ⟨false, s.regs.get .rsp + s.regs.get .rbp * 8#64 + BitVec.ofNat 64 (8 * n.val), 8⟩] := by
  have safe : ∀ i : Fin 8, ((groupRound i.val).all fun p => p.1.traceSafe) = true := by decide +kernel
  rw [roundCode_access _ _ live (safe n)]
  have forms : ∀ i : Fin 8,
      (groupRound i.val).filterMap (fun p => match p.1 with
        | .addIndexed _ base off => some (base, off) | _ => none) =
        [(.rcx, BitVec.ofNat 64 (8 * i.val)), (.rsp, BitVec.ofNat 64 (8 * i.val))] := by decide +kernel
  have applyForms (ops : List (RoundOp × Nat)) :
      ops.flatMap (fun p => roundRead s.regs p.1) =
        (ops.filterMap (fun p => match p.1 with | .addIndexed _ base off => some (base, off) | _ => none)).map
          (fun (base, off) => (⟨false, s.regs.get base + s.regs.get .rbp * 8#64 + off, 8⟩ :
            Crypto.ARM64.Imported.DataAccess)) := by
    induction ops with
    | nil => rfl
    | cons head tail ih =>
      obtain ⟨op, width⟩ := head
      rw [List.flatMap_cons, ih]
      cases op <;> simp [roundRead]
  rw [applyForms, forms]
  rfl

end Crypto.SHA512Block.X86_64
