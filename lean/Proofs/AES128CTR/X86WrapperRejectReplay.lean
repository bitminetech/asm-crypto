import Proofs.AES128CTR.X86FrameTrace
import Proofs.AES128CTR.X86CtrWrapperReturn

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller caller_enter_execution entered_caller_state move move_effect immediate immediate_effect)
open Crypto.HMACSHA256.X86_64 (returnCode savedBase)
open Crypto.X86_64 (savedReg)

def wrapperGuardFirst : List Instr := [subtractHeader, checkCapacity]
def wrapperGuardLast : List Instr := [compareCount, checkCount]

theorem wrapper_at (base : Val) (off : Nat) :
    wrapperPC base off = CtrRoutine.wrapper.address base + BitVec.ofNat 64 off := by
  rw [wrapperPC, CtrRoutine.address, CtrRoutine.offset, BitVec.ofNat_add, BitVec.add_assoc]

set_option maxRecDepth 8192 in
theorem wrapper_fragments_checked :
    checkFragment .wrapper 0 (callerEnter 712#64 7) = true ∧
    checkFragment .wrapper 0x11 wrapperReadCode = true ∧
    checkFragment .wrapper 0x2b wrapperGuardFirst = true ∧
    checkFragment .wrapper 0x31 wrapperGuardLast = true ∧
    checkFragment .wrapper 0x6f (returnCode 712#64 7) = true := by
  decide +kernel

private theorem guard_first_data (authority : Authority) (s : Cpu) : DataGrants authority wrapperGuardFirst s :=
  ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, True.intro⟩

private theorem guard_last_data (authority : Authority) (s : Cpu) : DataGrants authority wrapperGuardLast s :=
  ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, True.intro⟩

structure WrapperEntryGrants (authority : Authority) (s : Cpu) : Prop where
  fields : WrapperHeaderRead s
  enter : DataGrants authority (callerEnter 712#64 7) s
  read : DataGrants authority wrapperReadCode (wrapperEnter s)

def wrapperGuardEvents (s : Cpu) : List Crypto.X86_64.Event :=
  let ready := wrapperRead s
  let first := execute wrapperGuardFirst ready
  ((observations (callerEnter 712#64 7) s ++ observations wrapperReadCode (wrapperEnter s)) ++
    observations wrapperGuardFirst ready) ++
    if first.rip = ready.rip + 6#64 then observations wrapperGuardLast first else []

def wrapperRejectEvents (s : Cpu) : List Crypto.X86_64.Event :=
  wrapperGuardEvents s ++ observations (returnCode 712#64 7) (wrapperGuard s)

attribute [local irreducible] wrapperRead wrapperEnter wrapperGuard wrapperReturn

set_option maxRecDepth 8192 in
theorem wrapper_guard_observed (base : Val) (s : Cpu) (authority : Authority)
    (access : WrapperEntryGrants authority s) (live : s.ms = none) (pc : s.rip = wrapperPC base 0)
    (target : canonical (wrapperPC base 0x6f) = true) (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base authority) :
    CtrNativeRun base authority s (wrapperGuardEvents s) (wrapperGuard s) ∧
      (wrapperGuardEvents s).length = if (wrapperOutputCapacity s).toNat < 24 then 16 else 18 := by
  let opened := wrapperEnter s
  let ready := wrapperRead s
  let first := execute wrapperGuardFirst ready
  have prep : opened = enteredCaller s 712#64 7 := by
    simpa only [opened, wrapperEnter] using caller_enter_execution s 712#64 7 live
  obtain ⟨entryLive, entryPC, _, _⟩ := entered_caller_state s 712#64 7
  have openedLive : opened.ms = none := (congrArg Cpu.ms prep).trans (entryLive.trans live)
  have openedPC : opened.rip = wrapperPC base 0x11 := by
    have cursor : opened.rip = s.rip + 17#64 := (congrArg Cpu.rip prep).trans entryPC
    rw [cursor, pc, wrapper_pc_plus]
  have enteredLive : (execute (callerEnter 712#64 7) s).ms = none := by
    simpa only [opened, wrapperEnter] using openedLive
  have start := fragment_observed wrapper_fragments_checked.1
    (pc.trans (wrapper_at base 0)) code entry access.enter enteredLive
  have entered : CtrNativeRun base authority s (observations (callerEnter 712#64 7) s) opened := by simpa only [opened, wrapperEnter] using start
  obtain ⟨fields, capacity, cursor⟩ := wrapper_entry_effect base s live pc access.fields
  have readLive : (execute wrapperReadCode opened).ms = none := by
    simpa only [opened, wrapperRead] using fields.live
  have loaded := fragment_observed wrapper_fragments_checked.2.1
    (openedPC.trans (wrapper_at base 0x11)) (entered.keeps_code entry code) entry access.read readLive
  have headers : CtrNativeRun base authority opened (observations wrapperReadCode opened) ready := by simpa only [ready, opened, wrapperRead] using loaded
  have prefixRun := entered.append headers
  have canonicalBranch : canonical (ready.rip + 0x44#64) = true := by
    rw [show ready.rip = _ from cursor, wrapper_pc_plus]
    exact target
  obtain ⟨firstPC, firstLive⟩ := capacity_branch_effect ready fields.live canonicalBranch
  have branch : first.rip = wrapperPC base (if (wrapperOutputCapacity s).toNat < 24 then 0x6f else 0x31) := by
    change (step checkCapacity (step subtractHeader ready)).rip = _
    rw [firstPC, show ready.regs.get .rcx = _ from capacity, show ready.rip = _ from cursor, wrapper_pc_plus, wrapper_pc_plus]
    split <;> rfl
  have checked := fragment_observed wrapper_fragments_checked.2.2.1
    (cursor.trans (wrapper_at base 0x2b)) (prefixRun.keeps_code entry code) entry (guard_first_data authority ready) firstLive
  have beforeCount := prefixRun.append checked
  have nextPC : ready.rip + 6#64 = wrapperPC base 0x31 := by rw [show ready.rip = _ from cursor, wrapper_pc_plus]
  have shape : wrapperGuard s = if first.rip = ready.rip + 6#64 then execute wrapperGuardLast first else first := by
    rw [wrapperGuard]
    rfl
  by_cases under : (wrapperOutputCapacity s).toNat < 24
  · have apart : wrapperPC base 0x6f ≠ wrapperPC base 0x31 := by
      unfold wrapperPC
      intro h
      exact (by decide : BitVec.ofNat 64 (ctrOffset + 0x6f) ≠ BitVec.ofNat 64 (ctrOffset + 0x31))
        ((BitVec.add_right_inj base).mp h)
    have skip : ¬first.rip = ready.rip + 6#64 := by rw [branch, if_pos under, nextPC]; exact apart
    have stop : wrapperGuard s = first := by rw [shape, if_neg skip]
    rw [stop, if_pos under, wrapperGuardEvents, if_neg skip, List.append_nil]
    exact ⟨beforeCount, by simp only [List.length_append, observations_length]; decide +kernel⟩
  · have atCount : first.rip = wrapperPC base 0x31 := by rw [branch, if_neg under]
    have advances : first.rip = ready.rip + 6#64 := atCount.trans nextPC.symm
    have after : wrapperGuard s = execute wrapperGuardLast first := by rw [shape, if_pos advances]
    have countLive : (execute wrapperGuardLast first).ms = none := by
      rw [← after]
      exact (wrapper_guard_effect base s live pc access.fields target).1.live
    have finished := fragment_observed wrapper_fragments_checked.2.2.2.1
      (atCount.trans (wrapper_at base 0x31)) (beforeCount.keeps_code entry code) entry (guard_last_data authority first) countLive
    have rest : CtrNativeRun base authority first (observations wrapperGuardLast first) (wrapperGuard s) := by rw [after]; exact finished
    rw [if_neg under, wrapperGuardEvents, if_pos advances]
    exact ⟨beforeCount.append rest, by simp only [List.length_append, observations_length]; decide +kernel⟩

theorem wrapper_guard_native (base : Val) (s : Cpu) (authority : Authority)
    (access : WrapperEntryGrants authority s) (live : s.ms = none) (pc : s.rip = wrapperPC base 0)
    (target : canonical (wrapperPC base 0x6f) = true) (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base authority) :
    ∃ events, CtrNativeRun base authority s events (wrapperGuard s) ∧
      events.length = if (wrapperOutputCapacity s).toNat < 24 then 16 else 18 :=
  ⟨_, wrapper_guard_observed base s authority access live pc target code entry⟩

set_option maxRecDepth 8192 in
theorem wrapper_reject_observed (base : Val) (s : Cpu) (authority : Authority)
    (access : WrapperEntryGrants authority s) (live : s.ms = none) (pc : s.rip = wrapperPC base 0)
    (target : canonical (wrapperPC base 0x6f) = true) (link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (short : (wrapperOutputCapacity s).toNat < 24 + (wrapperInputCount s).toNat)
    (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base authority)
    (returnReads : DataGrants authority (returnCode 712#64 7) (wrapperGuard s)) :
    CtrNativeRun base authority s (wrapperRejectEvents s) (executeCtrReject s) ∧
      (wrapperRejectEvents s).length = (if (wrapperOutputCapacity s).toNat < 24 then 24 else 26) ∧
      (executeCtrReject s).regs.get .rax = 1#64 ∧
      (executeCtrReject s).regs.get .rsp = s.regs.get .rsp + 8#64 ∧
      (executeCtrReject s).rip = s.mem.readSize .q (s.regs.get .rsp) ∧
      (∀ i : Fin 6, (executeCtrReject s).regs.get (savedReg i) = s.regs.get (savedReg i)) ∧
      (∀ p, 48 ≤ (p - savedBase s).toNat → (executeCtrReject s).mem.read p = s.mem.read p) := by
  obtain ⟨guarded, frontSize⟩ := wrapper_guard_observed base s authority access live pc target code entry
  obtain ⟨status, stack, ret, running, registers, branch, frame⟩ :=
    wrapper_reject_effect base s live pc access.fields target link short
  have resultLive : (execute (returnCode 712#64 7) (wrapperGuard s)).ms = none := by
    simpa only [executeCtrReject, wrapperReturn] using running
  have returned := fragment_observed wrapper_fragments_checked.2.2.2.2
    (branch.trans (wrapper_at base 0x6f)) (guarded.keeps_code entry code) entry returnReads resultLive
  have finish : CtrNativeRun base authority (wrapperGuard s) (observations (returnCode 712#64 7) (wrapperGuard s)) (executeCtrReject s) := by
    simpa only [executeCtrReject, wrapperReturn] using returned
  refine ⟨guarded.append finish, ?_, status, stack, ret, registers, frame⟩
  simp only [wrapperRejectEvents, List.length_append, observations_length, show (returnCode 712#64 7).length = 8 from rfl, frontSize]
  split <;> rfl

theorem wrapper_reject_native (base : Val) (s : Cpu) (authority : Authority)
    (access : WrapperEntryGrants authority s) (live : s.ms = none) (pc : s.rip = wrapperPC base 0)
    (target : canonical (wrapperPC base 0x6f) = true) (link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (short : (wrapperOutputCapacity s).toNat < 24 + (wrapperInputCount s).toNat)
    (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base authority)
    (returnReads : DataGrants authority (returnCode 712#64 7) (wrapperGuard s)) :
    ∃ events, CtrNativeRun base authority s events (executeCtrReject s) ∧
      events.length = (if (wrapperOutputCapacity s).toNat < 24 then 24 else 26) ∧
      (executeCtrReject s).regs.get .rax = 1#64 ∧
      (executeCtrReject s).regs.get .rsp = s.regs.get .rsp + 8#64 ∧
      (executeCtrReject s).rip = s.mem.readSize .q (s.regs.get .rsp) ∧
      (∀ i : Fin 6, (executeCtrReject s).regs.get (savedReg i) = s.regs.get (savedReg i)) ∧
      (∀ p, 48 ≤ (p - savedBase s).toNat → (executeCtrReject s).mem.read p = s.mem.read p) :=
  ⟨_, wrapper_reject_observed base s authority access live pc target link short code entry returnReads⟩

def wrapperPublicRegisters : List GPR := [.rsp, .rdi, .rsi, .rdx, .rcx]

structure WrapperPublic (s t : Cpu) : Prop where
  registers : PublicRegisters wrapperPublicRegisters s t
  capacity : wrapperOutputCapacity s = wrapperOutputCapacity t
  count : wrapperInputCount s = wrapperInputCount t
  offset : s.mem.readSize .q (s.regs.get .rdx + 8#64) = t.mem.readSize .q (t.regs.get .rdx + 8#64)

theorem wrapper_stack_public {s t : Cpu} (same : WrapperPublic s t) : wrapperStack s = wrapperStack t := by
  simp only [wrapperStack, Crypto.Poly1305.X86_64.callerStack, same.registers.values .rsp (by simp [wrapperPublicRegisters])]

set_option maxRecDepth 8192 in
private theorem wrapper_reads_public (base : Val) {s t : Cpu} (same : WrapperPublic s t)
    (pc : s.rip = wrapperPC base 0) (liveS : s.ms = none) (liveT : t.ms = none)
    (a : WrapperHeaderRead s) (b : WrapperHeaderRead t) :
    observations wrapperReadCode (wrapperEnter s) = observations wrapperReadCode (wrapperEnter t) := by
  let args := wrapperReadCode.take 5
  let read := wrapperReadCode.drop 5
  let openedS := wrapperEnter s
  let openedT := wrapperEnter t
  have formulaS : openedS = enteredCaller s 712#64 7 := by simp only [openedS, wrapperEnter, caller_enter_execution _ _ _ liveS]
  have formulaT : openedT = enteredCaller t 712#64 7 := by simp only [openedT, wrapperEnter, caller_enter_execution _ _ _ liveT]
  obtain ⟨runningS, locS, regsS, _⟩ := entered_caller_state s 712#64 7
  obtain ⟨runningT, locT, regsT, _⟩ := entered_caller_state t 712#64 7
  have cursor : openedS.rip = openedT.rip := by rw [formulaS, formulaT, locS, locT, same.registers.pc]
  have entryS : openedS.ms = none := (congrArg Cpu.ms formulaS).trans (runningS.trans liveS)
  have entryT : openedT.ms = none := (congrArg Cpu.ms formulaT).trans (runningT.trans liveT)
  have arguments (u : Cpu) (live : u.ms = none) :
      let out := execute args u
      out.ms = none ∧ out.regs.get .r12 = u.regs.get .rdx ∧ out.regs.get .r13 = u.regs.get .rcx := by
    have code : execute args u = step (immediate .rax 1#64) (step (move .r13 .rcx)
        (step (move .r12 .rdx) (step (move .rbp .rsi) (step (move .rbx .rdi) u)))) := rfl
    dsimp only
    rw [code]
    rw [move_effect _ .rbx .rdi live, move_effect _ .rbp .rsi (by exact live), move_effect _ .r12 .rdx (by exact live),
      move_effect _ .r13 .rcx (by exact live), immediate_effect _ .rax 1#64 rfl (by exact live)]
    simp (config := {decide := true}) only [live, Regs.get_set_same, Regs.get_set_ne, and_self]
  obtain ⟨argsS, srcS, dstS⟩ := arguments openedS entryS
  obtain ⟨argsT, srcT, dstT⟩ := arguments openedT entryT
  obtain ⟨head, loc⟩ := public_fragment (ops := args) (known := []) ⟨cursor, by simp⟩ (by decide +kernel) argsS argsT
  have inPtrs (r : GPR) (safe : .rsp ≠ r) (member : r ∈ wrapperPublicRegisters) : openedS.regs.get r = openedT.regs.get r := by
    rw [formulaS, formulaT, regsS, regsT, Regs.get_set_ne _ _ _ _ safe, Regs.get_set_ne _ _ _ _ safe]
    exact same.registers.values r member
  have ready : PublicRegisters [.r12, .r13] (execute args openedS) (execute args openedT) := by
    refine ⟨loc.pc, ?_⟩
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact srcS.trans ((inPtrs .rdx (by decide) (by simp [wrapperPublicRegisters])).trans srcT.symm)
    · exact dstS.trans ((inPtrs .rcx (by decide) (by simp [wrapperPublicRegisters])).trans dstT.symm)
  have shape : args ++ read = wrapperReadCode := List.take_append_drop 5 _
  have pcT := same.registers.pc.symm.trans pc
  have right := (public_fragment (ops := read) ready (by decide +kernel)
    (by rw [← Crypto.Poly1305.X86_64.execute_append, shape]; simpa only [openedS, wrapperRead] using (wrapper_entry_effect base s liveS pc a).1.live)
    (by rw [← Crypto.Poly1305.X86_64.execute_append, shape]; simpa only [openedT, wrapperRead] using (wrapper_entry_effect base t liveT pcT b).1.live)).1
  rw [← shape, observations_append, observations_append]
  exact congrArg₂ List.append head right

set_option maxRecDepth 8192 in
theorem wrapper_guard_public_trace (base : Val) {s t : Cpu} (same : WrapperPublic s t)
    (pc : s.rip = wrapperPC base 0) (liveS : s.ms = none) (liveT : t.ms = none)
    (a : WrapperHeaderRead s) (b : WrapperHeaderRead t)
    (target : canonical (wrapperPC base 0x6f) = true) : wrapperGuardEvents s = wrapperGuardEvents t := by
  have sp := same.registers.values .rsp (by simp [wrapperPublicRegisters])
  have prologue := caller_enter_public 712#64 7 same.registers.pc sp liveS liveT
  have headers := wrapper_reads_public base same pc liveS liveT a b
  have pcT := same.registers.pc.symm.trans pc
  obtain ⟨entryS, capS, locS⟩ := wrapper_entry_effect base s liveS pc a
  obtain ⟨entryT, capT, locT⟩ := wrapper_entry_effect base t liveT pcT b
  have branch (u : Cpu) (fields : WrapperEntryResult u (wrapperRead u)) (cursor : (wrapperRead u).rip = wrapperPC base 0x2b)
      (cap : (wrapperRead u).regs.get .rcx = wrapperOutputCapacity u) :
      let first := execute wrapperGuardFirst (wrapperRead u)
      first.ms = none ∧ first.rip = wrapperPC base (if (wrapperOutputCapacity u).toNat < 24 then 0x6f else 0x31) := by
    have jump : canonical ((wrapperRead u).rip + 0x44#64) = true := by rw [cursor, wrapper_pc_plus]; exact target
    obtain ⟨next, active⟩ := capacity_branch_effect (wrapperRead u) fields.live jump
    refine ⟨active, ?_⟩
    change (step checkCapacity (step subtractHeader (wrapperRead u))).rip = _
    rw [next, cap, cursor, wrapper_pc_plus, wrapper_pc_plus]
    split <;> rfl
  obtain ⟨startS, firstS⟩ := branch s entryS locS capS
  obtain ⟨startT, firstT⟩ := branch t entryT locT capT
  have guard : observations wrapperGuardFirst (wrapperRead s) = observations wrapperGuardFirst (wrapperRead t) :=
    public_final_instruction_of_live (known := []) (ops := [subtractHeader]) ⟨locS.trans locT.symm, by simp⟩
      (by decide +kernel) startS startT (fun _ => rfl)
  let left := execute wrapperGuardFirst (wrapperRead s)
  let right := execute wrapperGuardFirst (wrapperRead t)
  have equalPC : left.rip = right.rip := by rw [show left.rip = _ from firstS, show right.rip = _ from firstT, same.capacity]
  have continues : (left.rip = (wrapperRead s).rip + 6#64) ↔ (right.rip = (wrapperRead t).rip + 6#64) := by
    rw [equalPC, locS, locT]
  have tail : (if left.rip = (wrapperRead s).rip + 6#64 then observations wrapperGuardLast left else []) =
      if right.rip = (wrapperRead t).rip + 6#64 then observations wrapperGuardLast right else [] := by
    by_cases more : left.rip = (wrapperRead s).rip + 6#64
    · have moreT := continues.mp more
      rw [if_pos more, if_pos moreT]
      have last (u : Cpu) (live : u.ms = none) (origin : u.rip = wrapperPC base 0) (header : WrapperHeaderRead u)
          (selected : (execute wrapperGuardFirst (wrapperRead u)).rip = (wrapperRead u).rip + 6#64) :
          (execute wrapperGuardLast (execute wrapperGuardFirst (wrapperRead u))).ms = none := by
        have shape : wrapperGuard u = execute wrapperGuardLast (execute wrapperGuardFirst (wrapperRead u)) := by
          unfold wrapperGuard runGuard
          exact if_pos selected
        rw [← shape]
        exact (wrapper_guard_effect base u live origin header target).1.live
      exact public_final_instruction_of_live (known := []) (ops := [compareCount]) ⟨equalPC, by simp⟩
        (by decide +kernel) (last s liveS pc a more) (last t liveT pcT b moreT) (fun _ => rfl)
    · rw [if_neg more, if_neg (fun p => more (continues.mpr p))]
  unfold wrapperGuardEvents
  dsimp only
  rw [prologue, headers, guard]
  exact congrArg (_ ++ ·) tail

theorem wrapper_rejection_public_trace (base : Val) {s t : Cpu} (same : WrapperPublic s t)
    (pc : s.rip = wrapperPC base 0) (liveS : s.ms = none) (liveT : t.ms = none)
    (a : WrapperHeaderRead s) (b : WrapperHeaderRead t)
    (target : canonical (wrapperPC base 0x6f) = true)
    (short : (wrapperOutputCapacity s).toNat < 24 + (wrapperInputCount s).toNat) :
    wrapperRejectEvents s = wrapperRejectEvents t := by
  have shortT : (wrapperOutputCapacity t).toNat < 24 + (wrapperInputCount t).toNat := by rwa [← same.capacity, ← same.count]
  obtain ⟨left, jumpS⟩ := wrapper_guard_effect base s liveS pc a target
  obtain ⟨right, jumpT⟩ := wrapper_guard_effect base t liveT (same.registers.pc.symm.trans pc) b target
  have cursor : (wrapperGuard s).rip = (wrapperGuard t).rip := by rw [jumpS, jumpT, if_pos short, if_pos shortT]
  have stack := left.stack.trans ((wrapper_stack_public same).trans right.stack.symm)
  exact congrArg₂ List.append (wrapper_guard_public_trace base same pc liveS liveT a b target)
    (caller_return_public 712#64 7 cursor stack left.live right.live)

end Crypto.AES128CTR.X86_64
