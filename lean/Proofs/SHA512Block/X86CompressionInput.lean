import Proofs.SHA512Block.X86RoundEntry
import Proofs.SHA512Block.ScheduleFrame

namespace Crypto.SHA512Block.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64 project)
open Crypto.Reference.SHA512Block (messageSchedule roundConstant)
open Crypto.SHA512Block (extendMemorySchedule_outside)
open Crypto.SHA512Block.RISCV64 (StoredSchedule wordOffset extendMemorySchedule schedulePrefix_size)
open Crypto.HMACSHA256.ARM64 (writeWords_outside read64_eq_of_cells)

def expandedSchedule (s : Cpu) := extendScheduleRun 64 (unpackRun s 16)
def roundsEntry (s : Cpu) := run roundSetup (expandedSchedule s)
def compressorDigest (s : Cpu) := feedForward (runGroups (roundsEntry s) 10) 8

structure CompressionInput (s : Cpu) : Prop where
  input : UnpackInput s
  schedulePC : canonical (s.rip + 20#64) = true
  roundPC : canonical (s.rip + 143#64) = true
  hashRead : ∀ p : BitVec 64, (p - hashAddress s).toNat < 64 → 640 ≤ (p - s.regs.get .rsp).toNat
  tableRead : ∀ p : BitVec 64, (p - (s.rip + 1097#64)).toNat < 640 → 640 ≤ (p - s.regs.get .rsp).toNat
  constants : ∀ i : Fin 80, s.mem.readSize .q (s.rip + 1097#64 + wordOffset i.val) = roundConstant i

theorem expandedSchedule_view (s : Cpu) (ready : CompressionInput s) :
    ScheduleLoopView (unpackRun s 16) (expandedSchedule s) 16 64 := by
  have first := unpackRun_effect s ready.input 16 (by decide)
  apply extendScheduleRun_effect 64 _ 16 (by decide) first.ready _ first.index
  rw [first.pc, if_pos rfl]
  exact ready.schedulePC

private theorem expandedCursor (s : Cpu) (ready : CompressionInput s) :
    scheduleCursor (unpackRun s 16) = s.regs.get .rsp + 128#64 := by
  have first := unpackRun_effect s ready.input 16 (by decide)
  simp [scheduleCursor, scheduleEA, Ea.addr, Ea.offset, Scale.toVal, first.stack, first.index]

private theorem compressorSchedule (s : Cpu) (ready : CompressionInput s) :
    StoredSchedule (byteView (expandedSchedule s).mem) (s.regs.get .rsp)
      (messageSchedule (initialBlock s)) :=
  schedule80_reference (unpackRun s 16) (initialBlock s) (s.regs.get .rsp) (expandedCursor s ready)
    (unpackRun_effect s ready.input 16 (by decide)).index (unpackRun_effect s ready.input 16 (by decide)).ready
      (by rw [(unpackRun_effect s ready.input 16 (by decide)).pc, if_pos rfl]; exact ready.schedulePC)
    (unpackRun_reference s ready.input)

private theorem expanded_outside (s : Cpu) (ready : CompressionInput s) (p : BitVec 64)
    (outside : 640 ≤ (p - s.regs.get .rsp).toNat) :
    (byteView (expandedSchedule s).mem).cells p = (byteView s.mem).cells p := by
  have unpacked := unpackRun_effect s ready.input 16 (by decide)
  have schedule := expandedSchedule_view s ready
  rw [schedule.memory, expandedCursor s ready]
  have offset : (p - (s.regs.get .rsp + 128#64)).toNat = (p - s.regs.get .rsp).toNat - 128 := by
    rw [← BitVec.sub_sub]
    exact BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 128 ≤ _; omega)
  have later : 8 * 64 ≤ (p - (s.regs.get .rsp + 128#64)).toNat := by rw [offset]; omega
  rw [extendMemorySchedule_outside _ _ 64 (by decide) p later, unpacked.memory]
  exact writeWords_outside _ _ _ 16 p (by omega)

private theorem inWordSlice (base : BitVec 64) (n i j : Nat)
    (window : 8 * i + j < n) (fit : n < 2 ^ 64) :
    (base + wordOffset i + BitVec.ofNat 64 j - base).toNat < n := by
  rw [BitVec.add_assoc, BitVec.add_comm base, BitVec.add_sub_cancel, wordOffset, ← BitVec.ofNat_add,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact window

private theorem preserved_word (s : Cpu) (ready : CompressionInput s)
    (base : BitVec 64) (n : Nat) (fit : n < 2 ^ 64)
    (outside : ∀ p, (p - base).toNat < n → 640 ≤ (p - s.regs.get .rsp).toNat)
    (i : Nat) (hi : 8 * (i + 1) ≤ n) :
    (expandedSchedule s).mem.readSize .q (base + wordOffset i) =
      s.mem.readSize .q (base + wordOffset i) := by
  rw [byteView_read64, byteView_read64]
  apply read64_eq_of_cells
  intro j
  apply expanded_outside s ready
  exact outside _ (inWordSlice base n i j.val (by have := j.isLt; omega) fit)

private theorem inputHash_congr (s t : Cpu)
    (words : ∀ i < 8, t.mem.readSize .q (digestWordAddress t i) = s.mem.readSize .q (digestWordAddress s i)) :
    inputHash t = inputHash s := by
  simp only [inputHash, words 0 (by decide), words 1 (by decide), words 2 (by decide), words 3 (by decide),
    words 4 (by decide), words 5 (by decide), words 6 (by decide), words 7 (by decide)]

theorem compressorEntry_pc (s : Cpu) (ready : CompressionInput s) :
    (roundsEntry s).rip = s.rip + 143#64 := by
  have unpack := unpackRun_effect s ready.input 16 (by decide)
  have expanded := expandedSchedule_view s ready
  have setup := roundSetup_effect (expandedSchedule s) expanded.live
  rw [roundsEntry, setup.pc, expanded.pc, unpack.pc, if_pos rfl, if_pos (by decide : 64 ≠ 0 ∧ 16 + 64 = 80),
    BitVec.add_assoc s.rip, BitVec.add_assoc s.rip]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem compressorDigest_reference (s : Cpu) (ready : CompressionInput s) (i : Fin 8) :
    (compressorDigest s).mem.readSize .q (digestWordAddress s i.val) =
      (Crypto.Reference.SHA512Block.compress (initialBlock s) (inputHash s)).words.get i := by
  let expanded := expandedSchedule s
  let round := roundsEntry s
  have unpack := unpackRun_effect s ready.input 16 (by decide)
  have scheduled := expandedSchedule_view s ready
  have setup : RoundSetupView expanded round := roundSetup_effect expanded scheduled.live
  have stack : round.regs.get .rsp = s.regs.get .rsp := setup.stack.trans (scheduled.stack.trans unpack.stack)
  have hashPtr : round.regs.get .rdi = s.regs.get .rdi := setup.hashPtr.trans (scheduled.hash.trans unpack.hash)
  have canon : canonical round.rip = true := by
    change canonical (roundsEntry s).rip = true
    rw [compressorEntry_pc s ready]
    exact ready.roundPC
  have schedule (j : Fin 80) :
      round.mem.readSize .q (round.regs.get .rsp + wordOffset j.val) = (messageSchedule (initialBlock s))[j.val]! := by
    rw [setup.memory, stack, byteView_read64]
    apply compressorSchedule s ready j.val
    rw [show (messageSchedule (initialBlock s)).size = 80 from schedulePrefix_size _ 64]
    exact j.isLt
  have tableBase : round.regs.get .rcx = s.rip + 1097#64 := by
    rw [setup.table, show expanded.rip = _ from scheduled.pc, unpack.pc, if_pos rfl, if_pos (by decide : 64 ≠ 0 ∧ 16 + 64 = 80),
      BitVec.add_assoc s.rip, BitVec.add_assoc s.rip]
    rfl
  have table (j : Fin 80) :
      round.mem.readSize .q (round.regs.get .rcx + wordOffset j.val) = roundConstant j := by
    rw [setup.memory, tableBase, preserved_word s ready _ 640 (by decide) ready.tableRead _ (by have := j.isLt; omega)]
    exact ready.constants j
  have hashPtrExpanded : expanded.regs.get .rdi = s.regs.get .rdi := scheduled.hash.trans unpack.hash
  have hashExpanded : inputHash expanded = inputHash s := by
    apply inputHash_congr
    intro j hj
    have point : digestWordAddress expanded j = digestWordAddress s j := by
      simp only [digestWordAddress, hashAddress, hashPtrExpanded]
    rw [point]
    exact preserved_word s ready (hashAddress s) 64 (by decide) ready.hashRead j (by omega)
  have hashRound : inputHash round = inputHash s := by
    apply (inputHash_congr expanded round ?_).trans hashExpanded
    intro j _
    simp only [setup.memory, digestWordAddress, hashAddress, hashPtr, hashPtrExpanded]
  have working : workingState (project round) = inputHash round := (setup.hash.trans hashExpanded).trans hashRound.symm
  have digest := digestAfterRounds round (initialBlock s) setup.awake setup.counter canon schedule table working i
  have point : digestWordAddress round i.val = digestWordAddress s i.val := by
    simp only [digestWordAddress, hashAddress, hashPtr]
  rw [point, hashRound] at digest
  exact digest

structure X86CompressorProgress (s out : Cpu) : Prop where
  stack : out.regs.get .rsp = s.regs.get .rsp
  hash : out.regs.get .rdi = s.regs.get .rdi
  live : out.ms = none
  pc : out.rip = s.rip + 1058#64
  outside : ∀ p, 640 ≤ (p - s.regs.get .rsp).toNat → 64 ≤ (p - hashAddress s).toNat →
    (byteView out.mem).cells p = (byteView s.mem).cells p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem compressorDigest_progress (s : Cpu) (ready : CompressionInput s) :
    X86CompressorProgress s (compressorDigest s) := by
  let expanded := expandedSchedule s
  let enter := roundsEntry s
  let rounds := runGroups enter 10
  have unpack := unpackRun_effect s ready.input 16 (by decide)
  have staged := expandedSchedule_view s ready
  have setup : RoundSetupView expanded enter := roundSetup_effect expanded staged.live
  have canonicalEnter : canonical enter.rip = true := by rw [show enter.rip = _ from compressorEntry_pc s ready]; exact ready.roundPC
  have loop : RoundLoopProgress enter rounds 10 := runGroups_effect enter setup.awake setup.counter canonicalEnter 10 (by decide)
  have feed := feedForward_effect rounds loop.live 8 (by decide)
  have earlyHash : enter.regs.get .rdi = s.regs.get .rdi := setup.hashPtr.trans (staged.hash.trans unpack.hash)
  have keptHash : rounds.regs.get .rdi = enter.regs.get .rdi :=
    runGroups_keeps_reg enter setup.awake setup.counter canonicalEnter 10 (by decide) .rdi (by decide) (by decide +kernel)
  have finalHash : rounds.regs.get .rdi = s.regs.get .rdi := keptHash.trans earlyHash
  refine ⟨?_, ?_, feed.2.1, ?_, ?_⟩
  · unfold compressorDigest
    rw [feed.1, loop.schedule, setup.stack, staged.stack, unpack.stack]
  · unfold compressorDigest
    rw [feed.1, finalHash]
  · unfold compressorDigest
    rw [feedForward_pc rounds loop.live 8 (by decide), loop.pc, if_neg (by decide : ¬ 10 < 10),
      show enter.rip = _ from compressorEntry_pc s ready, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · intro p stack hash
    have prior : 64 ≤ (p - hashAddress rounds).toNat := by simpa only [hashAddress, finalHash] using hash
    have keep := feedForward_outside rounds loop.live p prior
    change (byteView (feedForward rounds 8).mem).cells p = _
    have keepCell : (byteView (feedForward rounds 8).mem).cells p = (byteView rounds.mem).cells p :=
      congrArg (fun b => some (none, b)) keep
    rw [keepCell, loop.memory, setup.memory]
    exact expanded_outside s ready p stack

end Crypto.SHA512Block.X86_64
