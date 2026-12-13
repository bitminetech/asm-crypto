import Proofs.Poly1305.ARM64BlocksSerial
import Proofs.ARM64.ImportedABI
import Mathlib.Tactic.IntervalCases

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)

def blockIndex (base : Word) (s : Arm64.State) : Nat := (s.pc - base).toNat / 4

structure SameBlockPublic (base : Word) (s t : Arm64.State) : Prop where
  pc : s.pc = t.pc
  sp : s.sp = t.sp
  state : s.readReg64 .x0 = t.readReg64 .x0
  source : s.readReg64 .x1 = t.readReg64 .x1
  count : s.readReg64 .x2 = t.readReg64 .x2
  control : blockIndex base s < 6 → blocksCountWord s = blocksCountWord t
  link : s.readReg64 .lr = t.readReg64 .lr
  index : 11 ≤ blockIndex base s → blockIndex base s ≤ 15 → s.readReg64 .x9 = t.readReg64 .x9
  carry : blockIndex base s = 8 ∨ blockIndex base s = 15 → s.pstate.c = t.pstate.c

theorem SameBlockPublic.entry {base : Word} {s t : Arm64.State} (pc : s.pc = base) (pc' : t.pc = base)
    (sp : s.sp = t.sp) (state : s.readReg64 .x0 = t.readReg64 .x0) (source : s.readReg64 .x1 = t.readReg64 .x1)
    (count : s.readReg64 .x2 = t.readReg64 .x2)
    (control : blocksCountWord s = blocksCountWord t) (link : s.readReg64 .lr = t.readReg64 .lr) : SameBlockPublic base s t := by
  refine ⟨pc.trans pc'.symm, sp, state, source, count, fun _ => control, link, ?_, ?_⟩
  · simp [blockIndex, pc]
  · simp [blockIndex, pc]

private theorem image_length (base : Word) : (blocksImage base).code.length = 224 := by
  change (blocksImage 0#64).code.length = 224
  decide +kernel

private theorem read_word_room {prog : Arm64.Program} {off : Nat} {word : BitVec 32}
    (h : prog.readWordOff off = some word) : off % 4 = 0 ∧ off + 4 ≤ prog.code.length := by
  unfold Arm64.Program.readWordOff at h
  split at h
  · contradiction
  · rename_i aligned
    have alignment : off % 4 = 0 := by simpa only [not_not] using aligned
    split at h
    · rename_i a b c d rest shape
      have size := congrArg List.length shape
      simp only [List.length_drop, List.length_cons] at size
      exact ⟨alignment, by omega⟩
    · contradiction

private theorem site_decodes :
    ∀ j : Fin 56, decodeAt blocksImage (4 * j.val) = blocksProgram[j.val]? := by decide +kernel

theorem declared_site {base : Word} {s : Arm64.State} {i : Arm64.Instr}
    (declared : (blocksImage base).fetch s.pc = some i) :
    ∃ j < 56, s.pc = base + BitVec.ofNat 64 (4 * j) ∧ blocksProgram[j]? = some i := by
  let off := (s.pc - base).toNat
  unfold Arm64.Program.fetch at declared
  split at declared
  · contradiction
  · change ((blocksImage base).readWordOff off).bind Arm64.decode = some i at declared
    obtain ⟨word, first, second⟩ := Option.bind_eq_some_iff.mp declared
    obtain ⟨aligned, inside⟩ := read_word_room first
    rw [image_length] at inside
    let j := off / 4
    have position : 4 * j = off := by dsimp [j]; omega
    have bounds : j < 56 := by omega
    refine ⟨j, bounds, ?_, ?_⟩
    · rw [position]
      exact (address_reconstruct _ _).symm
    · rw [← site_decodes ⟨j, bounds⟩]
      change ((blocksImage 0#64).readWordOff (4 * j)).bind Arm64.decode = _
      rw [position]
      exact declared

private theorem blockIndex_site {base : Word} {s : Arm64.State} {j : Nat}
    (bound : j < 56) (pc : s.pc = base + BitVec.ofNat 64 (4 * j)) : blockIndex base s = j := by
  rw [blockIndex, pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

@[local simp] private theorem sp_update_flags (s : Arm64.State) (flags : Arm64.PState) :
    (s.setPState flags).sp = s.sp := by cases s; rfl

@[local simp] private theorem sp_update_mem (s : Arm64.State) (m : Arm64.Memory) :
    (s.setMem m).sp = s.sp := by cases s; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 26000000 in
set_option maxErrors 16 in
private theorem block_step_public {base : Word} {s t : Arm64.State} {i : Arm64.Instr} {j : Nat}
    (bound : j < 56) (pc : s.pc = base + BitVec.ofNat 64 (4 * j)) (decoded : blocksProgram[j]? = some i)
    (same : SameBlockPublic base s t)
    (liveS : (execute i s).status = .Running) (liveT : (execute i t).status = .Running) :
    instructionObservation i s = instructionObservation i t ∧
      (j ≠ 55 → SameBlockPublic base (execute i s) (execute i t)) := by
  have site := blockIndex_site bound pc
  have pcT := same.pc.symm.trans pc
  have stack := same.sp
  have ptr := same.state
  have data := same.source
  have count := same.count
  have control := same.control
  have link := same.link
  have ix := same.index
  have carry := same.carry
  rw [site] at control ix carry
  clear same site
  interval_cases j <;>
    simp (config := {decide := true}) [blocksProgram, blocksEnter, blocksGuard, clearTail, copyTailByte, selectTail,
      blockInput, blockAdd, blockMultiply, blockFold, blocksFinish, repeatBlocks, addImm, subImm,
      readWord, setReg, mul, mulHigh, adds, adc] at decoded
  all_goals subst i
  all_goals
    try have sameControl := control (by decide)
    try have sameIndex := ix (by decide) (by decide)
    try have sameCarry := carry (by decide)
  all_goals
    simp only [instructionObservation, execute] at *
    simp (config := {decide := true}) [Arm64.execInstWithSvc, Arm64.execLdr, Arm64.execLdp,
      Arm64.execStr, Arm64.execStp, Arm64.execAddSubImm, Arm64.execAddSubCarry, Arm64.execMoveWide,
      Arm64.execCondSelect, Arm64.execDataProc3, Arm64.execLogicalImm, Arm64.evalLogical, Arm64.evalAddSub,
      Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned, Arm64.evalAddrMode,
      Arm64.extendVal, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg,
      Arm64.ConditionHolds, Arm64.Memory.readSized, Arm64.Memory.writeSized] at liveS liveT
  all_goals repeat' split at liveS
  all_goals repeat' split at liveT
  all_goals try contradiction
  all_goals refine ⟨?_, fun notReturn => ?_⟩
  all_goals first | exact (notReturn rfl).elim | apply SameBlockPublic.mk | skip
  all_goals
    simp_all [instructionObservation, execute, blockIndex, blocksCountWord, Arm64.execInstWithSvc,
      Arm64.execLdr, Arm64.execLdp, Arm64.execStr, Arm64.execStp, Arm64.execAddSubImm, Arm64.execAddSubCarry,
      Arm64.execMoveWide, Arm64.execCondSelect, Arm64.execDataProc3, Arm64.execLogicalImm,
      Arm64.evalLogical, Arm64.evalAddSub, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg,
      Arm64.checkRegSPAligned, Arm64.evalAddrMode, Arm64.extendVal, Arm64.shiftVal, Arm64.shift64,
      Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64,
      Arm64.State.setPState, Arm64.State.setMem, Arm64.State.spAligned, Arm64.State.advancePC, Arm64.State.setPC,
      Arm64.RegFile.read, Arm64.RegFile.write,
      Arm64.ConditionHolds, Arm64.Memory.readSized, Arm64.Memory.writeSized, dataAccesses,
      BitVec.add_assoc, address_delta, -BitVec.toNat_add, -BitVec.toNat_sub,
      Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6,
      Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13,
      Arm64.Reg.x14, Arm64.Reg.x15, Arm64.Reg.x16, Arm64.Reg.lr]
  all_goals try (split <;> simp_all [BitVec.add_assoc, address_delta, -BitVec.toNat_add, -BitVec.toNat_sub])
  all_goals done

private def ordinary (i : Arm64.Instr) : Bool := decide (i ≠ .ret .lr)

private theorem tail_ordinary (n : Nat) : (prepareTailCode n).all ordinary = true := by
  have zero : clearTail.all ordinary = true := by decide +kernel
  have byte : copyTailByte.all ordinary = true := by decide +kernel
  have select : selectTail.all ordinary = true := by decide +kernel
  have loop : (tailCopyCode n).all ordinary = true := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [tailCopyCode, List.all_append, ih, byte, Bool.and_self]
  simp only [prepareTailCode, List.all_append, zero, loop, select, Bool.and_self]

private theorem cycle_ordinary (n : Nat) : (blockCycle n).all ordinary = true := by
  unfold blockCycle cycleSetup
  simp only [List.all_append, show blocksGuard.all ordinary = true by decide +kernel,
    show blockInput.all ordinary = true by decide +kernel, show blockAdd.all ordinary = true by decide +kernel,
    show blockMultiply.all ordinary = true by decide +kernel, show blockFold.all ordinary = true by decide +kernel,
    show [repeatBlocks].all ordinary = true by decide +kernel, Bool.and_true, Bool.true_and]
  split
  · exact tail_ordinary _
  · rfl

private theorem loop_ordinary (n : Nat) : (blockLoop n).all ordinary = true := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [blockLoop]
    split
    · rfl
    · rw [List.all_append, cycle_ordinary, ih (n - 16) (by omega)]
      rfl

private theorem blocks_before_return (n : Nat) : (blocksPath n).dropLast.all ordinary = true := by
  have nonempty : leaveBlocks ≠ [] := by decide +kernel
  have prologue : blocksEnter.all ordinary = true := by decide +kernel
  have epilogue : leaveBlocks.dropLast.all ordinary = true := by decide +kernel
  simp only [blocksPath, List.dropLast_append_of_ne_nil nonempty, List.all_append, prologue, loop_ordinary, epilogue,
    Bool.and_self]

private theorem Replay.first_event {base : Word} {s out : Arm64.State} {i : Arm64.Instr} {code : List Arm64.Instr}
    {obs : List InstructionObservation} (run : Replay (blocksImage base) s (i :: code) obs out) :
    ∃ rest, obs = instructionObservation i s :: rest ∧ Replay (blocksImage base) (execute i s) code rest out := by
  cases run with
  | step _ _ _ tail => exact ⟨_, rfl, tail⟩

private theorem blocks_trace {base : Word} {s t out out' : Arm64.State} {code : List Arm64.Instr}
    {left right : List InstructionObservation} (first : Replay (blocksImage base) s code left out)
    (second : Replay (blocksImage base) t code right out') (same : SameBlockPublic base s t)
    (noEarlyRet : code.dropLast.all ordinary = true) : left = right := by
  induction first generalizing t out' right with
  | nil => cases second; rfl
  | @step s out i code left _ declared _ tail ih =>
    obtain ⟨right, rfl, next⟩ := second.first_event
    obtain ⟨j, bound, pc, site⟩ := declared_site declared
    obtain ⟨event, publicNext⟩ := block_step_public bound pc site same tail.running next.running
    rw [event]
    cases code with
    | nil => cases tail; cases next; rfl
    | cons x xs =>
      simp only [List.dropLast_cons₂, List.all_cons, Bool.and_eq_true] at noEarlyRet
      have beforeReturn : j ≠ 55 := by
        intro last
        subst j
        have op : Arm64.Instr.ret .lr = i := Option.some.inj
          ((show blocksProgram[55]? = some (.ret .lr) by decide +kernel).symm.trans site)
        subst i
        simp [ordinary] at noEarlyRet
      rw [ih next (publicNext beforeReturn) noEarlyRet.2]

theorem blocks_public_trace {base : Word} {s t out out' : Arm64.State} {n : Nat}
    {left right : List InstructionObservation} (first : Replay (blocksImage base) s (blocksPath n) left out)
    (second : Replay (blocksImage base) t (blocksPath n) right out') (same : SameBlockPublic base s t) : left = right :=
  blocks_trace first second same (blocks_before_return n)

end Crypto.Poly1305.ARM64
