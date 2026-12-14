import Proofs.AES128CTR.X86ScheduleLoop
import Proofs.AES128CTR.X86SubWordReplay

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataPermitted execute_append move move_effect)
open Crypto.X86_64 (DataByte)

set_option maxRecDepth 8192 in
theorem schedule_fragments_checked :
    checkFragment .expand 0x110 [scheduleIndexReset] = true ∧
    checkFragment .expand 0x113 schedulePackCode = true ∧
    checkFragment .expand 0x14c [scheduleForwardArgs, scheduleForwardCall] = true ∧
    checkFragment .expand 0x158 scheduleLatch = true := by decide +kernel

structure ScheduleRoundPermissions (base : Val) (a : Authority) (s : Cpu) : Prop where
  low : DataPermitted a ⟨false, scheduleRawBase s, 8⟩
  high : DataPermitted a ⟨false, scheduleRawBase s + 8#64, 8⟩
  stackRead : ∀ i : Fin 5, DataPermitted a ⟨false, s.regs.get .rsp - 40#64 + BitVec.ofNat 64 (8 * i.val), 8⟩
  stackWrite : ∀ i : Fin 5, DataPermitted a ⟨true, s.regs.get .rsp - 40#64 + BitVec.ofNat 64 (8 * i.val), 8⟩
  read : ∀ i : Fin 8, DataPermitted a ⟨false, laneAddress (scheduleSlot s) i, 8⟩
  write : ∀ i : Fin 8, DataPermitted a ⟨true, laneAddress (scheduleSlot s) i, 8⟩
  transpose : TransposePermissions base a
  bitReadOnly : ∀ ph : Fin 3, ∀ p, DataByte ⟨false, base + BitVec.ofNat 64 (bitMaskOffset ph), 8⟩ p → ¬a.writable p
  byteReadOnly : ∀ i : Fin 12, ∀ p, DataByte ⟨false, base + BitVec.ofNat 64 (byteMaskOffset i), 8⟩ p → ¬a.writable p
  direction : DataPermitted a ⟨false, bitsliceDirectionAddress base false, 8⟩

private theorem schedule_call_data (a : Authority) (s : Cpu) (live : s.ms = none)
    (slot : DataPermitted a ⟨true, encryptCallStack s, 8⟩) : DataGrants a [scheduleForwardArgs, scheduleForwardCall] s := by
  have status : (execute [scheduleForwardArgs] s).ms = none := by
    change (step scheduleForwardArgs s).ms = none
    rw [scheduleForwardArgs, bitslice_direction_argument_effect _ _ live]
    exact live
  have stack : (execute [scheduleForwardArgs] s).regs.get .rsp = s.regs.get .rsp := by
    change (step scheduleForwardArgs s).regs.get .rsp = _
    rw [scheduleForwardArgs, bitslice_direction_argument_effect _ _ live, Regs.get_set_ne _ _ _ _ (by decide : GPR.rsi ≠ .rsp)]
  exact direct_call_data _ _ [scheduleForwardArgs] 0x1a8#64 status (by decide +kernel) (by decide +kernel) stack slot

def scheduleRoundEvents (s : Cpu) : List Crypto.X86_64.Event :=
  ((observations schedulePackCode s ++ observations [scheduleForwardArgs, scheduleForwardCall] (scheduleStaged s)) ++
    bitsliceEvents (enterScheduleSlot s)) ++ observations scheduleLatch (executeBitslice (enterScheduleSlot s))

def scheduleLoopEvents (s : Cpu) : Nat → List Crypto.X86_64.Event
  | 0 => []
  | n + 1 => scheduleLoopEvents s n ++ scheduleRoundEvents (runScheduleRounds s n)

attribute [local irreducible] executeBitslice scheduleStaged enterScheduleSlot

set_option maxRecDepth 8192 in
theorem schedule_round_observed (base : Val) (a : Authority) (s : Cpu) (n : Fin 11)
    (live : s.ms = none) (pc : s.rip = expandPC base 0x113) (index : s.regs.get .r12 = BitVec.ofNat 64 n.val)
    (access : ScheduleRoundAccess base s) (perms : ScheduleRoundPermissions base a s)
    (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    CtrNativeRun base a s (scheduleRoundEvents s) (executeScheduleRound s) ∧ (scheduleRoundEvents s).length ≤ 387 := by
  let staged := scheduleStaged s
  let ready := enterScheduleSlot s
  let packed := executeBitslice ready
  obtain ⟨_, _, stageRegs, stagePC, active⟩ := stage_schedule_round_effect s live
  have stagedCode : execute schedulePackCode s = staged := by unfold staged scheduleStaged; rfl
  have prepared := fragment_observed schedule_fragments_checked.2.1 (pc.trans (expand_at base _))
    code entry (schedule_pack_data a s live perms.low perms.high perms.write) active
  rw [stagedCode] at prepared
  have atCall : staged.rip = expandPC base 0x14c := by
    rw [← stagedCode, stagePC, pc, expandPC, expandPC, BitVec.add_assoc]
    rfl
  have sp : staged.regs.get .rsp = s.regs.get .rsp := by
    rw [← stagedCode]
    exact stageRegs .rsp (by decide) (by decide) (by decide) (by decide)
  have grant : DataPermitted a ⟨true, encryptCallStack staged, 8⟩ := by
    have address : encryptCallStack staged = s.regs.get .rsp - 40#64 + BitVec.ofNat 64 (8 * (4 : Fin 5).val) := by
      simp [encryptCallStack, sp, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [address]
    exact perms.stackWrite 4
  obtain ⟨call, ptr, _, kept⟩ := schedule_call_effect base s live pc access.bitTarget
  have callCode : execute [scheduleForwardArgs, scheduleForwardCall] staged = ready := by unfold ready enterScheduleSlot; rfl
  have called := fragment_observed schedule_fragments_checked.2.2.1 (atCall.trans (expand_at base _))
    (prepared.keeps_code entry code) entry (schedule_call_data a staged (by rwa [← stagedCode]) grant)
    (by rw [callCode]; exact call.live)
  rw [callCode] at called
  have front := prepared.append called
  have frame : leafStack ready = s.regs.get .rsp - 40#64 := by
    rw [leafStack, show ready.regs.get .rsp = encryptCallStack staged from call.stack, encryptCallStack, sp]
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have rights : BitslicePermissions base a ready :=
    ⟨perms.transpose, perms.bitReadOnly, perms.byteReadOnly,
      fun i => by rw [frame]; exact perms.stackWrite ⟨i.val, by have := i.isLt; omega⟩,
      fun i => by rw [frame]; exact perms.stackRead i,
      fun i => by rw [ptr]; exact perms.read i,
      by rw [access.transpose.directionPointer]; exact perms.direction,
      fun i => by rw [ptr]; exact perms.write i⟩
  have ret : canonical (ready.mem.readSize .q (ready.regs.get .rsp)) = true := by rw [call.link]; exact access.afterCall
  obtain ⟨transposed, bodySize⟩ := bitslice_native_observed base a ready call.live call.pc access.transpose.branches
    access.transpose.literals access.transpose.workspace ret rights (front.keeps_code entry code) entry
  have before := front.append transposed
  obtain ⟨_, resume, _, savedIndex, _, _, _, running, _⟩ :=
    bitslice_leaf_effect ready base call.live call.pc access.transpose.branches access.transpose.literals access.transpose.workspace ret
  have atLatch : packed.rip = expandPC base 0x158 := resume.trans call.link
  have stageIndex : (scheduleStaged s).regs.get .r12 = s.regs.get .r12 := by
    rw [← (show execute schedulePackCode s = scheduleStaged s from stagedCode)]
    exact stageRegs _ (by decide) (by decide) (by decide) (by decide)
  have current : packed.regs.get .r12 = BitVec.ofNat 64 n.val :=
    savedIndex.trans ((kept _ (by decide) (by decide)).trans (stageIndex.trans index))
  have finalLive := (schedule_latch_effect base packed n running current atLatch access.repeatSlot).2.2.1
  have latchData : DataGrants a scheduleLatch packed := ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, True.intro⟩
  have done := fragment_observed schedule_fragments_checked.2.2.2 (atLatch.trans (expand_at base _))
    (before.keeps_code entry code) entry latchData finalLive
  have last : CtrNativeRun base a packed (observations scheduleLatch packed) (executeScheduleRound s) := by
    simpa only [executeScheduleRound, packed, ready] using done
  change (bitsliceEvents (enterScheduleSlot s)).length ≤ 367 at bodySize
  exact ⟨before.append last, by
    simp only [scheduleRoundEvents, List.length_append, observations_length,
      show schedulePackCode.length = 15 by decide +kernel, show [scheduleForwardArgs, scheduleForwardCall].length = 2 from rfl,
      show scheduleLatch.length = 3 from rfl]
    omega⟩

structure SchedulePackingPermissions (base : Val) (a : Authority) (s : Cpu) : Prop where
  source : ∀ n, n + 8 ≤ 176 → DataPermitted a ⟨false, s.regs.get .rsp + BitVec.ofNat 64 n, 8⟩
  stackRead : ∀ i : Fin 5, DataPermitted a ⟨false, s.regs.get .rsp - 40#64 + BitVec.ofNat 64 (8 * i.val), 8⟩
  stackWrite : ∀ i : Fin 5, DataPermitted a ⟨true, s.regs.get .rsp - 40#64 + BitVec.ofNat 64 (8 * i.val), 8⟩
  outputRead : ∀ n, n + 8 ≤ 704 → DataPermitted a ⟨false, s.regs.get .rbp + BitVec.ofNat 64 n, 8⟩
  outputWrite : ∀ n, n + 8 ≤ 704 → DataPermitted a ⟨true, s.regs.get .rbp + BitVec.ofNat 64 n, 8⟩
  transpose : TransposePermissions base a
  bitReadOnly : ∀ ph : Fin 3, ∀ p, DataByte ⟨false, base + BitVec.ofNat 64 (bitMaskOffset ph), 8⟩ p → ¬a.writable p
  byteReadOnly : ∀ i : Fin 12, ∀ p, DataByte ⟨false, base + BitVec.ofNat 64 (byteMaskOffset i), 8⟩ p → ¬a.writable p
  direction : DataPermitted a ⟨false, bitsliceDirectionAddress base false, 8⟩

attribute [local irreducible] executeScheduleRound

set_option maxRecDepth 8192 in
theorem schedule_loop_observed (base : Val) (a : Authority) (s : Cpu) (n : Nat) (limit : n ≤ 11)
    (live : s.ms = none) (pc : s.rip = expandPC base 0x113) (index : s.regs.get .r12 = 0#64)
    (access : ∀ i : Fin 11, ScheduleRoundAccess base (runScheduleRounds s i.val)) (apart : ScheduleDisjoint s)
    (perms : SchedulePackingPermissions base a s) (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    CtrNativeRun base a s (scheduleLoopEvents s n) (runScheduleRounds s n) ∧ (scheduleLoopEvents s n).length ≤ 387 * n := by
  induction n with
  | zero => exact ⟨.nil s, by simp [scheduleLoopEvents]⟩
  | succ n ih =>
    let i : Fin 11 := ⟨n, by omega⟩
    let prior := runScheduleRounds s n
    obtain ⟨began, headSize⟩ := ih (by omega)
    have shape := schedule_loop_effect base s n (by omega) pc live index access apart
    have onLoop : prior.rip = expandPC base 0x113 := by rw [shape.pc, if_pos (show n < 11 by omega)]
    have raw : scheduleRawBase prior = s.regs.get .rsp + BitVec.ofNat 64 (16 * n) := by
      rw [scheduleRawBase, shape.stack, show prior.regs.get .r12 = BitVec.ofNat 64 i.val from shape.index, (schedule_shift i).2]
    have slot : scheduleSlot prior = s.regs.get .rbp + BitVec.ofNat 64 (64 * n) := by
      rw [scheduleSlot, shape.baseKey, show prior.regs.get .r12 = BitVec.ofNat 64 i.val from shape.index, (schedule_shift i).1]
    have rights : ScheduleRoundPermissions base a prior := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, perms.transpose, perms.bitReadOnly, perms.byteReadOnly, perms.direction⟩
      · rw [raw]
        exact perms.source _ (by omega)
      · rw [raw, BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add]
        exact perms.source _ (by omega)
      · intro j; rw [shape.stack]; exact perms.stackRead j
      · intro j; rw [shape.stack]; exact perms.stackWrite j
      · intro j
        rw [laneAddress, slot, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact perms.outputRead _ (by have := j.isLt; omega)
      · intro j
        rw [laneAddress, slot, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact perms.outputWrite _ (by have := j.isLt; omega)
    obtain ⟨ran, tailSize⟩ := schedule_round_observed base a prior i shape.live onLoop shape.index
      (access i) rights (began.keeps_code entry code) entry
    change (scheduleRoundEvents (runScheduleRounds s n)).length ≤ 387 at tailSize
    exact ⟨began.append ran, by rw [scheduleLoopEvents, List.length_append, Nat.mul_succ]; omega⟩

theorem schedule_loop_native (base : Val) (a : Authority) (s : Cpu) (n : Nat) (limit : n ≤ 11)
    (live : s.ms = none) (pc : s.rip = expandPC base 0x113) (index : s.regs.get .r12 = 0#64)
    (access : ∀ i : Fin 11, ScheduleRoundAccess base (runScheduleRounds s i.val)) (apart : ScheduleDisjoint s)
    (perms : SchedulePackingPermissions base a s) (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    ∃ events, CtrNativeRun base a s events (runScheduleRounds s n) ∧ events.length ≤ 387 * n :=
  ⟨_, schedule_loop_observed base a s n limit live pc index access apart perms code entry⟩

def schedulePublicRegisters : List GPR := [.rsp, .rbp, .r12]

set_option maxRecDepth 8192 in
private theorem schedule_pack_public {s t : Cpu} (same : PublicRegisters schedulePublicRegisters s t)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    observations schedulePackCode s = observations schedulePackCode t := by
  let addressCode := scheduleLoadWords.take 2
  let readCode := scheduleLoadWords.drop 2
  let indexedS := execute addressCode s
  let indexedT := execute addressCode t
  let loadedS := execute scheduleLoadWords s
  let loadedT := execute scheduleLoadWords t
  have prefixValues (u : Cpu) (active : u.ms = none) :
      let out := execute addressCode u
      out.regs.get .rax = u.regs.get .r12 <<< 4 ∧ out.regs.get .rsp = u.regs.get .rsp ∧ out.ms = none := by
    change let out := step ⟨.shift .shl .q (.reg .rax) (.imm8 4#8), 4⟩ (step (move .rax .r12) u)
      out.regs.get .rax = u.regs.get .r12 <<< 4 ∧ out.regs.get .rsp = u.regs.get .rsp ∧ out.ms = none
    dsimp only
    rw [move_effect _ _ _ active, step_shift_reg_nonzero .shl .q .rax _ (by exact active) (by decide)]
    simp (config := {decide := true}) [Flags.shiftCount, Cpu.getReg, Value.writeView_q, Value.trunc_q, Regs.get_set_same, Regs.get_set_ne, active]
  obtain ⟨indexS, spS, goS⟩ := prefixValues s liveS
  obtain ⟨indexT, spT, goT⟩ := prefixValues t liveT
  obtain ⟨head, ready⟩ := public_fragment (known := []) (ops := addressCode) ⟨same.pc, by simp⟩ (by decide +kernel) goS goT
  have publicAddr : PublicRegisters [.rsp, .rax] indexedS indexedT := by
    refine ⟨ready.pc, ?_⟩
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · rw [show indexedS.regs.get .rsp = _ from spS, show indexedT.regs.get .rsp = _ from spT]
      exact same.values .rsp (by simp [schedulePublicRegisters])
    · rw [show indexedS.regs.get .rax = _ from indexS, show indexedT.regs.get .rax = _ from indexT,
        same.values .r12 (by simp [schedulePublicRegisters])]
  have memS := key_load_effect s liveS
  have memT := key_load_effect t liveT
  have loadedLiveS : loadedS.ms = none := (congrArg Cpu.ms memS).trans liveS
  have loadedLiveT : loadedT.ms = none := (congrArg Cpu.ms memT).trans liveT
  have loadShape : addressCode ++ readCode = scheduleLoadWords := List.take_append_drop 2 _
  have reads := (public_fragment (ops := readCode) publicAddr (by decide +kernel)
    (by rw [← execute_append, loadShape]; exact loadedLiveS)
    (by rw [← execute_append, loadShape]; exact loadedLiveT)).1
  have front : observations scheduleLoadWords s = observations scheduleLoadWords t := by
    rw [← loadShape, observations_append, observations_append]
    exact congrArg₂ List.append head reads
  obtain ⟨ptrS, _, activeS, cursorS⟩ := slot_arguments_effect loadedS loadedLiveS
  obtain ⟨ptrT, _, activeT, cursorT⟩ := slot_arguments_effect loadedT loadedLiveT
  have atArgs : loadedS.rip = loadedT.rip := by
    rw [show loadedS = _ from memS, show loadedT = _ from memT]
    exact congrArg (· + 16#64) same.pc
  have args := (public_fragment (ops := scheduleSlotArguments) (known := []) ⟨atArgs, by simp⟩
    (by decide +kernel) activeS activeT).1
  have slotEq : scheduleSlot loadedS = scheduleSlot loadedT := by
    rw [show loadedS = _ from memS, show loadedT = _ from memT]
    simp (config := {decide := true}) only [scheduleSlot, Regs.get_set_ne, same.values .rbp (by simp [schedulePublicRegisters]),
      same.values .r12 (by simp [schedulePublicRegisters])]
  have storePublic : PublicRegisters [.rdi] (execute scheduleSlotArguments loadedS) (execute scheduleSlotArguments loadedT) := by
    refine ⟨by rw [cursorS, cursorT, atArgs], ?_⟩
    intro r member
    rw [List.mem_singleton.mp member, ptrS, ptrT, Regs.get_set_same, Regs.get_set_same, slotEq]
  have shape : execute schedulePackCode s = execute scheduleStoreLanes (execute scheduleSlotArguments loadedS) := by
    simp only [schedulePackCode, execute_append, loadedS]
  have shapeT : execute schedulePackCode t = execute scheduleStoreLanes (execute scheduleSlotArguments loadedT) := by
    simp only [schedulePackCode, execute_append, loadedT]
  have stores := (public_fragment (ops := scheduleStoreLanes) storePublic (by decide +kernel)
    (by rw [← shape]; exact (stage_schedule_round_effect s liveS).2.2.2.2)
    (by rw [← shapeT]; exact (stage_schedule_round_effect t liveT).2.2.2.2)).1
  simp only [schedulePackCode, observations_append]
  exact congrArg₂ List.append (congrArg₂ List.append front args) stores

attribute [local semireducible] scheduleStaged enterScheduleSlot

set_option maxRecDepth 8192 in
private theorem schedule_round_public (base : Val) (n : Fin 11) {s t : Cpu} (same : PublicRegisters schedulePublicRegisters s t)
    (pc : s.rip = expandPC base 0x113) (index : s.regs.get .r12 = BitVec.ofNat 64 n.val)
    (liveS : s.ms = none) (liveT : t.ms = none) (a : ScheduleRoundAccess base s) (b : ScheduleRoundAccess base t) :
    scheduleRoundEvents s = scheduleRoundEvents t := by
  have pcT := same.pc.symm.trans pc
  have indexT := (same.values .r12 (by simp [schedulePublicRegisters])).symm.trans index
  have stage := schedule_pack_public same liveS liveT
  obtain ⟨_, _, keepS, cursorS, activeS⟩ := stage_schedule_round_effect s liveS
  obtain ⟨_, _, keepT, cursorT, activeT⟩ := stage_schedule_round_effect t liveT
  have loc : (scheduleStaged s).rip = (scheduleStaged t).rip := by
    change (execute schedulePackCode s).rip = (execute schedulePackCode t).rip
    rw [cursorS, cursorT, same.pc]
  have stackS : (scheduleStaged s).regs.get .rsp = s.regs.get .rsp := keepS .rsp (by decide) (by decide) (by decide) (by decide)
  have stackT : (scheduleStaged t).regs.get .rsp = t.regs.get .rsp := keepT .rsp (by decide) (by decide) (by decide) (by decide)
  have stack := stackS.trans ((same.values .rsp (by simp [schedulePublicRegisters])).trans stackT.symm)
  have args (u : Cpu) (live : u.ms = none) :
      (execute [scheduleForwardArgs] u).ms = none ∧ (execute [scheduleForwardArgs] u).regs.get .rsp = u.regs.get .rsp := by
    change (step scheduleForwardArgs u).ms = none ∧ (step scheduleForwardArgs u).regs.get .rsp = _
    rw [scheduleForwardArgs, bitslice_direction_argument_effect _ _ live, Regs.get_set_ne _ _ _ _ (by decide : .rsi ≠ GPR.rsp)]
    exact ⟨live, rfl⟩
  have argsS := args (scheduleStaged s) activeS
  have argsT := args (scheduleStaged t) activeT
  have site := direct_call_public (args := [scheduleForwardArgs]) 0x1a8#64 loc (by decide +kernel)
    argsS.1 argsT.1 (argsS.2.trans (stack.trans argsT.2.symm))
  obtain ⟨callS, ptrS, transModeS, savedS⟩ := schedule_call_effect base s liveS pc a.bitTarget
  obtain ⟨callT, ptrT, transModeT, savedT⟩ := schedule_call_effect base t liveT pcT b.bitTarget
  have target : scheduleSlot s = scheduleSlot t := by
    unfold scheduleSlot
    rw [same.values .rbp (by simp [schedulePublicRegisters]), same.values .r12 (by simp [schedulePublicRegisters])]
  have ready : PublicRegisters bitslicePublicRegisters (enterScheduleSlot s) (enterScheduleSlot t) := by
    refine ⟨callS.pc.trans callT.pc.symm, ?_⟩
    intro r member
    simp only [bitslicePublicRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact callS.stack.trans ((congrArg (· - 8#64) stack).trans callT.stack.symm)
    · exact ptrS.trans (target.trans ptrT.symm)
    · exact transModeS.trans transModeT.symm
  have lS := bitslice_entered_literals base _ callS.live callS.pc a.transpose.literals a.transpose.workspace
  have lT := bitslice_entered_literals base _ callT.live callT.pc b.transpose.literals b.transpose.workspace
  have transposed := bitslice_leaf_public_trace base ready callS.live callT.live callS.pc a.transpose.branches lS lT
    (by rw [bitslice_entered_direction _ callS.live a.transpose.workspace,
      bitslice_entered_direction _ callT.live b.transpose.workspace, a.transpose.direction, b.transpose.direction])
  have backS : canonical ((enterScheduleSlot s).mem.readSize .q ((enterScheduleSlot s).regs.get .rsp)) = true := by
    rw [callS.link]; exact a.afterCall
  have backT : canonical ((enterScheduleSlot t).mem.readSize .q ((enterScheduleSlot t).regs.get .rsp)) = true := by
    rw [callT.link]; exact b.afterCall
  obtain ⟨_, nextS, _, savedIndexS, _, _, _, goS, _⟩ := bitslice_leaf_effect (enterScheduleSlot s) base
    callS.live callS.pc a.transpose.branches a.transpose.literals a.transpose.workspace backS
  obtain ⟨_, nextT, _, savedIndexT, _, _, _, goT, _⟩ := bitslice_leaf_effect (enterScheduleSlot t) base
    callT.live callT.pc b.transpose.branches b.transpose.literals b.transpose.workspace backT
  have returnS := nextS.trans callS.link
  have returnT := nextT.trans callT.link
  have currentS := savedIndexS.trans ((savedS .r12 (by decide) (by decide)).trans
    ((keepS .r12 (by decide) (by decide) (by decide) (by decide)).trans index))
  have currentT := savedIndexT.trans ((savedT .r12 (by decide) (by decide)).trans
    ((keepT .r12 (by decide) (by decide) (by decide) (by decide)).trans indexT))
  have endS := (schedule_latch_effect base _ n goS currentS returnS a.repeatSlot).2.2.1
  have endT := (schedule_latch_effect base _ n goT currentT returnT b.repeatSlot).2.2.1
  have latch : observations scheduleLatch (executeBitslice (enterScheduleSlot s)) =
      observations scheduleLatch (executeBitslice (enterScheduleSlot t)) :=
    public_final_instruction_of_live (known := []) (ops := scheduleLatch.take 2)
      ⟨returnS.trans returnT.symm, by simp⟩ (by decide +kernel) endS endT (fun _ => rfl)
  exact congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append stage site) transposed) latch

set_option maxRecDepth 8192 in
theorem schedule_loop_public (base : Val) {s t : Cpu} (same : PublicRegisters schedulePublicRegisters s t)
    (n : Nat) (fits : n ≤ 11) (liveS : s.ms = none) (liveT : t.ms = none)
    (pc : s.rip = expandPC base 0x113) (zero : s.regs.get .r12 = 0#64)
    (a : ∀ i : Fin 11, ScheduleRoundAccess base (runScheduleRounds s i.val))
    (b : ∀ i : Fin 11, ScheduleRoundAccess base (runScheduleRounds t i.val))
    (apartS : ScheduleDisjoint s) (apartT : ScheduleDisjoint t) :
    scheduleLoopEvents s n = scheduleLoopEvents t n := by
  have pcT := same.pc.symm.trans pc
  have zeroT := (same.values .r12 (by simp [schedulePublicRegisters])).symm.trans zero
  induction n with
  | zero => rfl
  | succ n ih =>
    have limit : n ≤ 11 := by omega
    have more : n < 11 := by omega
    let r : Fin 11 := ⟨n, more⟩
    have left := schedule_loop_effect base s n limit pc liveS zero a apartS
    have right := schedule_loop_effect base t n limit pcT liveT zeroT b apartT
    have paired : PublicRegisters schedulePublicRegisters (runScheduleRounds s n) (runScheduleRounds t n) := by
      refine ⟨left.pc.trans right.pc.symm, ?_⟩
      intro r member
      simp only [schedulePublicRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl
      · rw [left.stack, right.stack, same.values .rsp (by simp [schedulePublicRegisters])]
      · rw [left.baseKey, right.baseKey, same.values .rbp (by simp [schedulePublicRegisters])]
      · exact left.index.trans right.index.symm
    have atRound : (runScheduleRounds s n).rip = expandPC base 0x113 := by rw [left.pc, if_pos more]
    exact congrArg₂ List.append (ih limit) (schedule_round_public base r paired atRound left.index left.live right.live (a r) (b r))

end Crypto.AES128CTR.X86_64
