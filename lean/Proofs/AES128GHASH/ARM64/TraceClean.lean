import Proofs.AES128GHASH.ARM64.Outer
import Proofs.AES128GHASH.ARM64.NativeInner
import Proofs.AES128GHASH.ARM64.Tail
import Proofs.ARM64.ImportedABI
import Mathlib.Tactic.IntervalCases

namespace AES128GHASH.ARM64

open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (decodeAt Replay)

def ghashProgram := beginCode ++ emptyGate ++ fullGate ++ clearTail ++ copyTailByte ++ selectTail ++
  prepareFull ++ body ++ latch ++ saveProduct ++ returnCode

private theorem program_expanded : ghashProgram =
  [.addSubImm .W64 .SUB .sp .sp 16#12 false,
   .ldp .W64 false (.gpr 4#5) (.gpr 5#5) (.Offset (.gpr 0#5) 0), .dataProc1 .W64 .REV (.gpr 4#5) (.gpr 4#5), .dataProc1 .W64 .REV (.gpr 5#5) (.gpr 5#5),
   .ldp .W64 false (.gpr 6#5) (.gpr 7#5) (.Offset (.gpr 1#5) 0), .dataProc1 .W64 .REV (.gpr 6#5) (.gpr 6#5), .dataProc1 .W64 .REV (.gpr 7#5) (.gpr 7#5),
   .moveWide .W64 .MOVZ (.gpr 15#5) 0xe100#16 48,
   .cbz .W64 false (.gpr 3#5) 0xa0#64,
   .addSubImm .W64 .SUBS .xzr (.gpr 3#5) 16#12 false, .bCond .CS 0x28#64,
   .stp .W64 .xzr .xzr (.Offset .sp 0), .moveWide .W64 .MOVZ .x9 0#16 0,
   .ldr .W32 .B8 false .x10 (.RegOffset .x2 .x9 .UXTX 0),
   .str .B8 .x10 (.RegOffset .sp .x9 .UXTX 0),
   .addSubImm .W64 .ADD .x9 .x9 1#12 false,
   .addSubShift .W64 .SUBS .xzr .x9 .x3 .LSL 0, .bCond .CC (-16#64),
   .addSubImm .W64 .ADD .x2 .sp 0#12 false, .moveWide .W64 .MOVZ .x3 16#16 0,
   .ldp .W64 false (.gpr 9#5) (.gpr 10#5) (.PostIndex (.gpr 2#5) 16), .dataProc1 .W64 .REV (.gpr 9#5) (.gpr 9#5), .dataProc1 .W64 .REV (.gpr 10#5) (.gpr 10#5),
   .logicalShift .W64 .EOR (.gpr 4#5) (.gpr 4#5) (.gpr 9#5) .LSL 0, .logicalShift .W64 .EOR (.gpr 5#5) (.gpr 5#5) (.gpr 10#5) .LSL 0, .addSubImm .W64 .SUB (.gpr 3#5) (.gpr 3#5) 16#12 false,
   .moveWide .W64 .MOVZ (.gpr 8#5) 0#16 0, .moveWide .W64 .MOVZ (.gpr 9#5) 0#16 0, .logicalShift .W64 .ORR (.gpr 10#5) .xzr (.gpr 6#5) .LSL 0, .logicalShift .W64 .ORR (.gpr 11#5) .xzr (.gpr 7#5) .LSL 0, .moveWide .W64 .MOVZ (.gpr 12#5) 128#16 0,
   .bitfield .W64 .SBFM (.gpr 13#5) (.gpr 4#5) 63 63,
   .extr .W64 (.gpr 4#5) (.gpr 4#5) (.gpr 5#5) 63,
   .bitfield .W64 .UBFM (.gpr 5#5) (.gpr 5#5) 63 62,
   .logicalShift .W64 .AND (.gpr 14#5) (.gpr 10#5) (.gpr 13#5) .LSL 0, .logicalShift .W64 .EOR (.gpr 8#5) (.gpr 8#5) (.gpr 14#5) .LSL 0,
   .logicalShift .W64 .AND (.gpr 14#5) (.gpr 11#5) (.gpr 13#5) .LSL 0, .logicalShift .W64 .EOR (.gpr 9#5) (.gpr 9#5) (.gpr 14#5) .LSL 0,
   .bitfield .W64 .SBFM (.gpr 13#5) (.gpr 11#5) 0 0,
   .extr .W64 (.gpr 11#5) (.gpr 10#5) (.gpr 11#5) 1,
   .bitfield .W64 .UBFM (.gpr 10#5) (.gpr 10#5) 1 63,
   .logicalShift .W64 .AND (.gpr 14#5) (.gpr 15#5) (.gpr 13#5) .LSL 0, .logicalShift .W64 .EOR (.gpr 10#5) (.gpr 10#5) (.gpr 14#5) .LSL 0,
   .addSubImm .W64 .SUBS (.gpr 12#5) (.gpr 12#5) 1#12 false, .bCond .NE (-52#64),
   .logicalShift .W64 .ORR (.gpr 4#5) .xzr (.gpr 8#5) .LSL 0, .logicalShift .W64 .ORR (.gpr 5#5) .xzr (.gpr 9#5) .LSL 0, .b (-156#64),
   .dataProc1 .W64 .REV (.gpr 4#5) (.gpr 4#5), .dataProc1 .W64 .REV (.gpr 5#5) (.gpr 5#5), .stp .W64 (.gpr 4#5) (.gpr 5#5) (.Offset (.gpr 0#5) 0),
   .addSubImm .W64 .ADD .sp .sp 16#12 false, .ret .lr] := by rfl

def blockIndex (base : BitVec 64) (s : Arm64.State) : Nat := (s.pc - base).toNat / 4

structure SameBlockPublic (base : BitVec 64) (s t : Arm64.State) : Prop where
  pc : s.pc = t.pc
  sp : s.sp = t.sp
  state : s.readReg64 .x0 = t.readReg64 .x0
  key : s.readReg64 .x1 = t.readReg64 .x1
  source : s.readReg64 .x2 = t.readReg64 .x2
  count : s.readReg64 .x3 = t.readReg64 .x3
  link : s.readReg64 .lr = t.readReg64 .lr
  index : 13 ≤ blockIndex base s → blockIndex base s ≤ 17 → s.readReg64 .x9 = t.readReg64 .x9
  rounds : 31 ≤ blockIndex base s → blockIndex base s ≤ 44 → s.readReg64 .x12 = t.readReg64 .x12
  zero : blockIndex base s = 44 → s.pstate.z = t.pstate.z
  carry : blockIndex base s = 10 ∨ blockIndex base s = 17 → s.pstate.c = t.pstate.c

theorem SameBlockPublic.entry {base : BitVec 64} {s t : Arm64.State} (pc : s.pc = base) (pc' : t.pc = base)
    (sp : s.sp = t.sp) (state : s.readReg64 .x0 = t.readReg64 .x0) (key : s.readReg64 .x1 = t.readReg64 .x1)
    (source : s.readReg64 .x2 = t.readReg64 .x2) (count : s.readReg64 .x3 = t.readReg64 .x3) (link : s.readReg64 .lr = t.readReg64 .lr) : SameBlockPublic base s t := by
  refine ⟨pc.trans pc'.symm, sp, state, key, source, count, link, ?_, ?_, ?_, ?_⟩
  all_goals simp [blockIndex, pc]

private theorem image_length (base : BitVec 64) : (image base).code.length = 212 := by
  change (image 0#64).code.length = 212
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
    ∀ j : Fin 53, decodeAt image (4 * j.val) = ghashProgram[j.val]? := by decide +kernel

theorem declared_site {base : BitVec 64} {s : Arm64.State} {i : Arm64.Instr}
    (declared : (image base).fetch s.pc = some i) :
    ∃ j < 53, s.pc = base + BitVec.ofNat 64 (4 * j) ∧ ghashProgram[j]? = some i := by
  let off := (s.pc - base).toNat
  unfold Arm64.Program.fetch at declared
  split at declared
  · contradiction
  · change ((image base).readWordOff off).bind Arm64.decode = some i at declared
    obtain ⟨word, first, second⟩ := Option.bind_eq_some_iff.mp declared
    obtain ⟨aligned, inside⟩ := read_word_room first
    rw [image_length] at inside
    let j := off / 4
    have position : 4 * j = off := by dsimp [j]; omega
    have bounds : j < 53 := by omega
    refine ⟨j, bounds, ?_, ?_⟩
    · rw [position]
      exact (address_reconstruct _ _).symm
    · rw [← site_decodes ⟨j, bounds⟩]
      change ((image 0#64).readWordOff (4 * j)).bind Arm64.decode = _
      rw [position]
      exact declared

private theorem blockIndex_site {base : BitVec 64} {s : Arm64.State} {j : Nat}
    (bound : j < 53) (pc : s.pc = base + BitVec.ofNat 64 (4 * j)) : blockIndex base s = j := by
  rw [blockIndex, pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

@[local simp] private theorem sp_update_flags (s : Arm64.State) (flags : Arm64.PState) :
    (s.setPState flags).sp = s.sp := by cases s; rfl

@[local simp] private theorem sp_update_mem (s : Arm64.State) (m : Arm64.Memory) :
    (s.setMem m).sp = s.sp := by cases s; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
set_option maxErrors 16 in
set_option linter.unusedSimpArgs false in
private theorem block_step_public {base : BitVec 64} {s t : Arm64.State} {i : Arm64.Instr} {j : Nat}
    (bound : j < 53) (pc : s.pc = base + BitVec.ofNat 64 (4 * j)) (decoded : ghashProgram[j]? = some i)
    (same : SameBlockPublic base s t)
    (liveS : (execute i s).status = .Running) (liveT : (execute i t).status = .Running) :
    instructionObservation i s = instructionObservation i t ∧
      (j ≠ 52 → SameBlockPublic base (execute i s) (execute i t)) := by
  have site := blockIndex_site bound pc
  have pcT := same.pc.symm.trans pc
  have stack := same.sp
  have ptr := same.state
  have keyPtr := same.key
  have data := same.source
  have count := same.count
  have link := same.link
  have ix := same.index
  have carry := same.carry
  have rounds := same.rounds
  have zero := same.zero
  rw [site] at ix carry rounds zero
  clear same site
  rw [program_expanded] at decoded
  interval_cases j <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at decoded
  all_goals subst i
  all_goals
    try have sameIndex := ix (by decide) (by decide)
    try have sameCarry := carry (by decide)
    try have sameRounds := rounds (by decide) (by decide)
    try have sameZero := zero (by decide)
  all_goals
    simp only [instructionObservation, execute] at *
    simp (config := {decide := true}) [Arm64.execInstWithSvc, Arm64.execAddSubShift, Arm64.execLogicalShift, Arm64.execBitfield,
      Arm64.execDataProc1, Arm64.execLdr, Arm64.execLdp,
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
    simp_all [instructionObservation, execute, blockIndex, Arm64.execInstWithSvc, Arm64.execAddSubShift,
      Arm64.execLogicalShift, Arm64.execBitfield, Arm64.execDataProc1,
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


def ordinary (i : Arm64.Instr) : Bool := decide (i ≠ .ret .lr)

private theorem Replay.first_event {base : BitVec 64} {s out : Arm64.State} {i : Arm64.Instr} {code : List Arm64.Instr}
    {obs : List InstructionObservation} (run : Replay (image base) s (i :: code) obs out) :
    ∃ rest, obs = instructionObservation i s :: rest ∧ Replay (image base) (execute i s) code rest out := by
  cases run with
  | step _ _ _ tail => exact ⟨_, rfl, tail⟩

theorem ghash_replay_trace {base : BitVec 64} {s t out out' : Arm64.State} {code : List Arm64.Instr}
    {left right : List InstructionObservation} (first : Replay (image base) s code left out)
    (second : Replay (image base) t code right out') (same : SameBlockPublic base s t)
    (noEarlyRet : code.dropLast.all ordinary = true) : left = right := by
  induction first generalizing t out' right with
  | nil => cases second; rfl
  | @step s out i code left _ declared _ tail ih =>
    obtain ⟨right, rfl, next⟩ := Replay.first_event second
    obtain ⟨j, bound, pc, site⟩ := declared_site declared
    obtain ⟨event, publicNext⟩ := block_step_public bound pc site same tail.running next.running
    rw [event]
    cases code with
    | nil => cases tail; cases next; rfl
    | cons x xs =>
      simp only [List.dropLast_cons₂, List.all_cons, Bool.and_eq_true] at noEarlyRet
      have beforeReturn : j ≠ 52 := by
        intro last
        subst j
        have op : Arm64.Instr.ret .lr = i := Option.some.inj
          ((show ghashProgram[52]? = some (.ret .lr) by decide +kernel).symm.trans site)
        subst i
        simp [ordinary] at noEarlyRet
      rw [ih next (publicNext beforeReturn) noEarlyRet.2]

#print axioms ghash_replay_trace
end AES128GHASH.ARM64
