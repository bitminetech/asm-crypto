import Proofs.AES128CTR.RISCV64WrapperRegions
import Proofs.AES128CTR.RISCV64PublicFragment

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Reg Access)
open Crypto.Poly1305.RISCV64 (PublicFlow)
open Crypto.Poly1305.RISCV64 (savedBase)

theorem wrapper_at (base : BitVec 64) (off : Nat) :
    wrapperPC base off = CtrRoutine.wrapper.address base + BitVec.ofNat 64 off := by
  simp [wrapperPC, CtrRoutine.address, CtrRoutine.offset, ctrOffset]

set_option maxRecDepth 8192 in
theorem wrapper_fragments_checked :
    checkFragment .wrapper 0 (wrapperEnterCode.map Op.core) = true ∧
    checkFragment .wrapper 0x38 wrapperReadCode = true ∧
    checkFragment .wrapper 0x4c [checkCapacity] = true ∧
    checkFragment .wrapper 0x50 [subtractHeader, checkCount] = true ∧
    checkFragment .wrapper 0x82 (wrapperLeaveCode.map Op.core) = true := by
  decide +kernel

private theorem first_guard_pc (base : BitVec 64) (s : CPU) (pc : s.pc = wrapperPC base 0x4c)
    (header : s.reg 6#5 = 24#64) :
    (checkCapacity.step s).pc = wrapperPC base (if (s.reg 5#5).toNat < 24 then 0x82 else 0x50) := by
  change (if BitVec.ult (s.reg 5#5) (s.reg 6#5) then {s with pc := s.pc + 0x36#64} else s.advance 4).pc = _
  simp only [header, BitVec.ult, show (24#64).toNat = 24 from rfl, decide_eq_true_eq]
  split
  · rw [pc, wrapper_pc_plus]
  · rw [Crypto.RISCV64.pc_advance, pc, wrapper_pc_plus]

def wrapperGuardEvents (s : CPU) : List (List Access) :=
  let ready := wrapperRead s
  let first := checkCapacity.step ready
  (((observations (wrapperEnterCode.map Op.core) s ++ observations wrapperReadCode (wrapperEnter s)) ++
    observations [checkCapacity] ready) ++ if first.pc = ready.pc + 4#64 then observations [subtractHeader, checkCount] first else [])

def wrapperRejectEvents (s : CPU) : List (List Access) :=
  wrapperGuardEvents s ++ observations (wrapperLeaveCode.map Op.core) (wrapperGuard s)

attribute [local irreducible] wrapperRead wrapperEnter wrapperGuard

set_option maxRecDepth 8192 in
theorem wrapper_guard_observed (base : BitVec 64) (s : CPU) {inputExtent outputExtent : Nat}
    (regions : WrapperEntryRegions s inputExtent outputExtent)
    (pc : s.pc = wrapperPC base 0) (code : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s) :
    CtrNativeRun base s (wrapperGuardEvents s) (wrapperGuard s) ∧ (wrapperGuardEvents s).length = if (wrapperOutputCapacity s).toNat < 24 then 23 else 25 := by
  let opened := wrapperEnter s
  let ready := wrapperRead s
  let first := checkCapacity.step ready
  have start := fragment_observed wrapper_fragments_checked.1
    (pc.trans (wrapper_at base 0)) code entry (wrapper_prologue_data_of_regions regions)
  rw [run_core] at start
  have entered : CtrNativeRun base s (observations (wrapperEnterCode.map Op.core) s) opened := by simpa only [opened, wrapperEnter] using start
  have openedPC : opened.pc = wrapperPC base 0x38 := by
    have cursor : opened.pc = s.pc + 56#64 := by
      simpa only [opened, wrapperEnter] using (wrapper_enter_effect s).2.2
    rw [cursor, pc, wrapper_pc_plus]
  have loaded := fragment_observed wrapper_fragments_checked.2.1
    (openedPC.trans (wrapper_at base 0x38)) (entered.keeps_code code) (entered.keeps_exec entry) (wrapper_reads_data_of_regions regions)
  have headers : CtrNativeRun base opened (observations wrapperReadCode opened) ready := by simpa only [ready, opened, wrapperRead] using loaded
  have prefixRun := entered.append headers
  obtain ⟨_, capacity, word, cursor⟩ := wrapper_read_effect base s pc (wrapper_header_read_of_regions regions)
  have checked := fragment_observed wrapper_fragments_checked.2.2.1
    (cursor.trans (wrapper_at base 0x4c)) (prefixRun.keeps_code code) (prefixRun.keeps_exec entry) (wrapper_capacity_data ready)
  have guard : CtrNativeRun base ready (observations [checkCapacity] ready) first := checked
  have beforeCount := prefixRun.append guard
  have firstPC := first_guard_pc base ready cursor word
  rw [show ready.reg 5#5 = _ from capacity] at firstPC
  have nextPC : ready.pc + 4#64 = wrapperPC base 0x50 := by rw [show ready.pc = _ from cursor, wrapper_pc_plus]
  have shape : wrapperGuard s = if first.pc = ready.pc + 4#64 then checkCount.step (subtractHeader.step first) else first := by
    rw [wrapperGuard]
    rfl
  by_cases under : (wrapperOutputCapacity s).toNat < 24
  · have apart : wrapperPC base 0x82 ≠ wrapperPC base 0x50 := by
      unfold wrapperPC
      intro h
      exact (by decide : BitVec.ofNat 64 (ctrOffset + 0x82) ≠ BitVec.ofNat 64 (ctrOffset + 0x50))
        ((BitVec.add_right_inj base).mp h)
    have stopped : ¬first.pc = ready.pc + 4#64 := by rw [show first.pc = _ from firstPC, if_pos under, nextPC]; exact apart
    rw [shape, if_neg stopped, if_pos under, wrapperGuardEvents, if_neg stopped, List.append_nil]
    exact ⟨beforeCount, by simp only [List.length_append, observations_length]; decide +kernel⟩
  · have atCount : first.pc = wrapperPC base 0x50 := by rw [show first.pc = _ from firstPC, if_neg under]
    have more : first.pc = ready.pc + 4#64 := atCount.trans nextPC.symm
    have after : wrapperGuard s = checkCount.step (subtractHeader.step first) := by rw [shape, if_pos more]
    have finished := fragment_observed wrapper_fragments_checked.2.2.2.1
      (atCount.trans (wrapper_at base 0x50)) (beforeCount.keeps_code code) (beforeCount.keeps_exec entry) (wrapper_count_data first)
    have rest : CtrNativeRun base first (observations [subtractHeader, checkCount] first) (wrapperGuard s) := by rw [after]; exact finished
    rw [if_neg under, wrapperGuardEvents, if_pos more]
    exact ⟨beforeCount.append rest, by simp only [List.length_append, observations_length]; decide +kernel⟩

set_option maxRecDepth 8192 in
theorem wrapper_reject_observed (base : BitVec 64) (s : CPU) {inputExtent outputExtent : Nat}
    (regions : WrapperEntryRegions s inputExtent outputExtent)
    (pc : s.pc = wrapperPC base 0) (link : (s.reg 1#5).toNat % 2 = 0)
    (short : (wrapperOutputCapacity s).toNat < 24 + (wrapperInputCount s).toNat)
    (code : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s) :
    CtrNativeRun base s (wrapperRejectEvents s) (executeCtrReject s) ∧
      (wrapperRejectEvents s).length = (if (wrapperOutputCapacity s).toNat < 24 then 38 else 40) ∧
      WrapperRejectionResult s (executeCtrReject s) := by
  obtain ⟨guarded, frontSize⟩ := wrapper_guard_observed base s regions pc code entry
  have fields := wrapper_header_read_of_regions regions
  obtain ⟨branch, rejected⟩ := wrapper_reject_effect base s pc fields link short
  have state := (wrapper_guard_effect base s pc fields).1
  have data := wrapper_epilogue_data_of_regions regions state.stack state.memory
  have returned := fragment_observed wrapper_fragments_checked.2.2.2.2
    (branch.trans (wrapper_at base 0x82)) (guarded.keeps_code code) (guarded.keeps_exec entry) data
  rw [run_core] at returned
  have finish : CtrNativeRun base (wrapperGuard s) (observations (wrapperLeaveCode.map Op.core) (wrapperGuard s)) (executeCtrReject s) := returned
  refine ⟨guarded.append finish, ?_, rejected⟩
  simp only [wrapperRejectEvents, List.length_append, observations_length, frontSize, show (wrapperLeaveCode.map Op.core).length = 15 by decide +kernel]
  split <;> rfl

theorem wrapper_guard_native (base : BitVec 64) (s : CPU) {inputExtent outputExtent : Nat}
    (regions : WrapperEntryRegions s inputExtent outputExtent)
    (pc : s.pc = wrapperPC base 0) (code : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s) :
    ∃ events, CtrNativeRun base s events (wrapperGuard s) ∧ events.length = if (wrapperOutputCapacity s).toNat < 24 then 23 else 25 :=
  ⟨_, wrapper_guard_observed base s regions pc code entry⟩

theorem wrapper_reject_native (base : BitVec 64) (s : CPU) {inputExtent outputExtent : Nat}
    (regions : WrapperEntryRegions s inputExtent outputExtent)
    (pc : s.pc = wrapperPC base 0) (link : (s.reg 1#5).toNat % 2 = 0)
    (short : (wrapperOutputCapacity s).toNat < 24 + (wrapperInputCount s).toNat)
    (code : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s) :
    ∃ events, CtrNativeRun base s events (executeCtrReject s) ∧
      events.length = (if (wrapperOutputCapacity s).toNat < 24 then 38 else 40) ∧
      WrapperRejectionResult s (executeCtrReject s) :=
  ⟨_, wrapper_reject_observed base s regions pc link short code entry⟩

def wrapperPublicRegisters : List Reg := [0#5, 2#5, 10#5, 11#5, 12#5, 13#5]

structure WrapperPublic (s t : CPU) : Prop where
  regs : PublicFlow wrapperPublicRegisters s t
  capacity : wrapperOutputCapacity s = wrapperOutputCapacity t
  count : wrapperInputCount s = wrapperInputCount t
  offset : s.mem.read64 (s.reg 12#5 + 8#64) = t.mem.read64 (t.reg 12#5 + 8#64)

theorem wrapper_stack_public {s t : CPU} (same : WrapperPublic s t) : wrapperStack s = wrapperStack t := by
  unfold wrapperStack Crypto.Poly1305.RISCV64.reservedStack
  rw [same.regs.regs 2#5 (by simp [wrapperPublicRegisters])]

set_option maxRecDepth 8192 in
theorem wrapper_guard_public_trace (base : BitVec 64) {s t : CPU} (same : WrapperPublic s t)
    (pc : s.pc = wrapperPC base 0) (a : WrapperHeaderRead s) (b : WrapperHeaderRead t) :
    wrapperGuardEvents s = wrapperGuardEvents t := by
  have pcT := same.regs.pc.symm.trans pc
  have save := public_fragment (ops := wrapperEnterCode.map Op.core) (selected := wrapperPublicRegisters) (by decide +kernel) same.regs
  have entered := save.2
  rw [run_core, run_core] at entered
  have fetch := public_fragment (ops := wrapperReadCode) (selected := []) (by decide +kernel) entered
  obtain ⟨left, capS, headerS, cursorS⟩ := wrapper_read_effect base s pc a
  obtain ⟨right, capT, headerT, cursorT⟩ := wrapper_read_effect base t pcT b
  have ready : PublicFlow [5#5, 6#5] (wrapperRead s) (wrapperRead t) := by
    refine ⟨cursorS.trans cursorT.symm, ?_⟩
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact capS.trans (same.capacity.trans capT.symm)
    · exact headerS.trans headerT.symm
  have guard := public_fragment (ops := [checkCapacity]) (selected := []) (by decide +kernel) ready
  let firstS := checkCapacity.step (wrapperRead s)
  let firstT := checkCapacity.step (wrapperRead t)
  have guardPC : firstS.pc = firstT.pc := guard.2.pc
  have tested : (firstS.pc = (wrapperRead s).pc + 4#64) ↔ (firstT.pc = (wrapperRead t).pc + 4#64) := by
    rw [guardPC, ready.pc]
  have tail : (if firstS.pc = (wrapperRead s).pc + 4#64 then observations [subtractHeader, checkCount] firstS else []) =
      if firstT.pc = (wrapperRead t).pc + 4#64 then observations [subtractHeader, checkCount] firstT else [] := by
    by_cases moreS : firstS.pc = (wrapperRead s).pc + 4#64
    · have moreT := tested.mp moreS
      rw [if_pos moreS, if_pos moreT]
      have relation : PublicFlow [] firstS firstT := guard.2
      exact public_final_fetch (ops := [subtractHeader]) (last := checkCount) (by decide +kernel) relation (fun _ => rfl)
    · have skipT := fun h => moreS (tested.mpr h)
      rw [if_neg moreS, if_neg skipT]
  unfold wrapperGuardEvents
  have headers : observations wrapperReadCode (wrapperEnter s) = observations wrapperReadCode (wrapperEnter t) := by
    simpa only [wrapperEnter] using fetch.1
  dsimp only
  rw [save.1, headers, guard.1]
  exact congrArg (_ ++ ·) tail

theorem wrapper_return_public {s t : CPU} (pc : s.pc = t.pc) (stack : s.reg 2#5 = t.reg 2#5) :
    observations (wrapperLeaveCode.map Op.core) s = observations (wrapperLeaveCode.map Op.core) t := by
  let prefixCode := (wrapperLeaveCode.map Op.core).take 14
  let ret : Op := .core (Crypto.Poly1305.RISCV64.scalar .ret 2)
  have code : wrapperLeaveCode.map Op.core = prefixCode ++ [ret] := by decide +kernel
  have same : PublicFlow [2#5] s t := ⟨pc, fun _ hit => List.mem_singleton.mp hit ▸ stack⟩
  rw [code]
  exact public_final_fetch (by decide +kernel) same (fun _ => rfl)

theorem wrapper_rejection_public_trace (base : BitVec 64) {s t : CPU} (same : WrapperPublic s t)
    (pc : s.pc = wrapperPC base 0) (a : WrapperHeaderRead s) (b : WrapperHeaderRead t)
    (short : (wrapperOutputCapacity s).toNat < 24 + (wrapperInputCount s).toNat) :
    wrapperRejectEvents s = wrapperRejectEvents t := by
  have shortT : (wrapperOutputCapacity t).toNat < 24 + (wrapperInputCount t).toNat := by
    rwa [← same.capacity, ← same.count]
  obtain ⟨left, branchS⟩ := wrapper_guard_effect base s pc a
  obtain ⟨right, branchT⟩ := wrapper_guard_effect base t (same.regs.pc.symm.trans pc) b
  have cursor : (wrapperGuard s).pc = (wrapperGuard t).pc := by
    rw [branchS, branchT, if_pos short, if_pos shortT]
  have frame := left.stack.trans ((wrapper_stack_public same).trans right.stack.symm)
  exact congrArg₂ List.append (wrapper_guard_public_trace base same pc a b) (wrapper_return_public cursor frame)

end Crypto.AES128CTR.RISCV64
