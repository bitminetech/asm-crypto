import Proofs.Poly1305.ARM64MacTraceCopy
import Proofs.Poly1305.MarkedTail

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents_append writeWords writeWords_canRead writeWords_canWrite writeWords_outside writeWords_byte writeWords_word)

def tailInput (s : Arm64.State) : Word := s.readReg64 .x20 + (s.readReg64 .x22 &&& (-16#64))

structure MacTailEntry (s : Arm64.State) : Prop where
  aligned : s.spAligned = true
  short : macTailCount s < 16
  nonzero : 0 < macTailCount s
  low : s.mem.canWrite (macTailStart s) 8 = true
  high : s.mem.canWrite (macTailStart s + 8#64) 8 = true
  input : ∀ i < macTailCount s, s.mem.canRead (tailInput s + BitVec.ofNat 64 i) 1 = true
  output : ∀ i < 16, s.mem.canWrite (macTailStart s + BitVec.ofNat 64 i) 1 = true
  controlLow : s.mem.canWrite (macControl s.sp) 8 = true
  controlHigh : s.mem.canWrite (macControl s.sp + 8#64) 8 = true
  separate : ∀ i < macTailCount s, 16 ≤ (tailInput s + BitVec.ofNat 64 i - macTailStart s).toNat

def macPreparePath (n : Nat) : List Arm64.Instr := macTailSetup ++ macCopyPath n ++ macTailArgs

structure PreparedTail (before after : Arm64.State) : Prop where
  pc : after.pc = before.pc + 72#64
  state : after.readReg64 .x0 = before.sp
  pointer : after.readReg64 .x1 = macTailStart before
  control : after.readReg64 .x2 = macControl before.sp
  length : blocksCountWord after = 16#64
  padding : blocksPadWord after = 0#64
  tag : after.readReg64 .x21 = before.readReg64 .x21
  sp : after.sp = before.sp
  live : after.status = before.status
  buffer : messageAt after.mem (macTailStart before) 16 =
    macTail (messageAt before.mem (tailInput before) (macTailCount before))
  frame : ∀ p, 32 ≤ (p - macTailStart before).toNat → after.mem.cells p = before.mem.cells p
  perm : ∀ p, after.mem.perm p = before.mem.perm p

private theorem zero_bytes (m : Arm64.Memory) (p : Word) (i : Nat) (fits : i < 16) :
    (writeWords m p (fun _ => 0#64) 2).read8 (p + BitVec.ofNat 64 i) = 0#8 := by
  let j : Fin 8 := ⟨i % 8, Nat.mod_lt _ (by decide)⟩
  have loc : p + BitVec.ofNat 64 i = p + BitVec.ofNat 64 (8 * (i / 8)) + BitVec.ofNat 64 j.val := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    dsimp [j]
    omega
  rw [loc, writeWords_byte _ _ _ 2 (i / 8) j (by omega) (by decide)]
  simp

private theorem copy_length (n : Nat) : (macCopyPath n).length = 5 * n := by
  have len : macTailCopy.length = 5 := by decide
  induction n with
  | zero => rfl
  | succ n ih => simp [macCopyPath, ih, len, Nat.mul_succ]

private theorem replay_permissions {image : Arm64.Program} {s out : Arm64.State} {code : List Arm64.Instr}
    {events : List InstructionObservation} (run : Replay image s code events out)
    (allowed : code.all localInstruction = true) (p : Word) : out.mem.perm p = s.mem.perm p := by
  induction run with
  | nil => rfl
  | step _ _ _ _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at allowed
    exact (ih allowed.2).trans (local_permissions _ allowed.1 _ _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem prepare_mac_tail {base : Word} (s : Arm64.State) (entry : MacTailEntry s)
    (pc : s.pc = base + 104#64) (code : (macImage base).CodeLoaded s.mem) (running : s.status = .Running) :
    ∃ out events, Replay (macImage base) s (macPreparePath (macTailCount s)) events out ∧
      events.length = 13 + 5 * macTailCount s ∧ PreparedTail s out ∧
      events = tailPreparationAt s.pc s.sp (tailInput s) (macTailCount s) := by
  let ready := runDecoded macTailSetup s
  obtain ⟨initial, source, target, index, count, tag, stack, live, moved⟩ :=
    mac_tail_setup_effect s entry.aligned entry.low entry.high
  have size : macTailCount ready = macTailCount s := congrArg BitVec.toNat count
  have readyPC : ready.pc = base + 124#64 := by rw [moved, pc, BitVec.add_assoc]; rfl
  obtain ⟨first, setup⟩ := fragment_replay mac_tail_setup_checked pc code (live.trans running)
  have kept := setup.keeps_code (checkStraightLine_permitted mac_tail_setup_checked) code
  have grants : MacCopyGrants ready := by
    refine ⟨by rw [size]; exact entry.short, by rw [size]; exact entry.nonzero, index, ?_, ?_, ?_⟩
    · intro i inside
      rw [initial, macTailSource, source]
      exact writeWords_canRead _ _ _ 2 _ _ (entry.input i (by rwa [← size]))
    · intro i inside
      rw [initial, target, writeWords_canWrite]
      exact entry.output i inside
    · intro i inside
      rw [macTailSource, source, target]
      exact entry.separate i (by rwa [← size])
  let n := macTailCount s
  let copied := runDecoded (macCopyPath n) ready
  have copyFacts : MacCopyResult ready copied n := mac_copy ready n grants (by rw [size])
  obtain ⟨second, copy⟩ := mac_copy_replay ready n readyPC kept (live.trans running) grants (by rw [size])
  have copiedPC : copied.pc = base + 144#64 := by
    rw [copyFacts.pc, size, if_neg (Nat.lt_irrefl _), readyPC, BitVec.add_assoc]
    rfl
  have markerOff : copied.readReg64 .x9 = BitVec.ofNat 64 n := by
    rw [copyFacts.count, count]
    simp [n, macTailCount]
  have dst : copied.readReg64 .x13 = macTailStart s := copyFacts.target.trans target
  have writable : copied.mem.canWrite (copied.readReg64 .x13 + copied.readReg64 .x9) 1 = true := by
    rw [copyFacts.canWrite, dst, markerOff, initial, writeWords_canWrite]
    exact entry.output n entry.short
  have copiedSP : copied.sp = s.sp := copyFacts.stack.trans stack
  have low : copied.mem.canWrite (macControl copied.sp) 8 = true := by
    rw [copyFacts.canWrite, copiedSP, initial, writeWords_canWrite]
    exact entry.controlLow
  have high : copied.mem.canWrite (macControl copied.sp + 8#64) 8 = true := by
    rw [copyFacts.canWrite, copiedSP, initial, writeWords_canWrite]
    exact entry.controlHigh
  let out := runDecoded macTailArgs copied
  obtain ⟨memory, state, pointer, control, keepTag, finalSP, finalLive, finalPC⟩ :=
    mac_tail_args_effect copied writable low high
  let marked := copied.mem.write8 (macTailStart s + BitVec.ofNat 64 n) 1#8
  have writes : out.mem = writeWords marked (macControl s.sp) (fun i => if i = 0 then 16#64 else 0#64) 2 := by
    rw [memory, dst, markerOff, copiedSP]
  have width : out.readReg64 .x2 = macControl s.sp := by rw [control, copiedSP]
  have lowWord : blocksCountWord out = 16#64 := by
    unfold blocksCountWord
    rw [width, writes]
    simpa using writeWords_word marked (macControl s.sp) (fun i => if i = 0 then 16#64 else 0#64) 2 0 (by decide) (by decide)
  have highWord : blocksPadWord out = 0#64 := by
    unfold blocksPadWord
    rw [width, writes]
    exact writeWords_word marked (macControl s.sp) (fun i => if i = 0 then 16#64 else 0#64) 2 1 (by decide) (by decide)
  have controlBase : macControl s.sp = macTailStart s + 16#64 := by
    simp [macControl, macTailStart, BitVec.add_assoc]
  obtain ⟨third, args⟩ := fragment_replay mac_tail_args_checked copiedPC
    (copy.keeps_code (mac_copy_local n) kept) (finalLive.trans (copyFacts.status.trans (live.trans running)))
  have run : Replay (macImage base) s (macPreparePath n) ((first ++ second) ++ third) out :=
    (setup.append copy).append args
  have codeAllowed : (macPreparePath n).all localInstruction = true := by
    simp [macPreparePath, checkStraightLine_permitted mac_tail_setup_checked,
      checkStraightLine_permitted mac_tail_args_checked, mac_copy_local]
  refine ⟨out, _, run, ?_, ⟨?_, state.trans (copyFacts.stack.trans stack), pointer.trans dst, width, lowWord, highWord,
    keepTag.trans (copyFacts.tag.trans tag), finalSP.trans (copyFacts.stack.trans stack),
    finalLive.trans (copyFacts.status.trans live), ?_, ?_, replay_permissions run codeAllowed⟩, ?_⟩
  · rw [run.event_count, macPreparePath, List.length_append, List.length_append, copy_length]
    have a : macTailSetup.length = 5 := by decide
    have b : macTailArgs.length = 8 := by decide
    rw [a, b]
    omega
  · rw [finalPC, copyFacts.pc, size, if_neg (Nat.lt_irrefl _), moved, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · apply messageAt_macTail _ _ _ _ _ entry.short
    intro i inside
    have apart : 16 ≤ (macTailStart s + BitVec.ofNat 64 i - macControl s.sp).toNat := by
      rw [controlBase, ← BitVec.sub_sub, address_delta, BitVec.toNat_sub]
      change 16 ≤ (2 ^ 64 - 16 + i % (2 ^ 64)) % (2 ^ 64)
      rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
      omega
    have unchanged : out.mem.read8 (macTailStart s + BitVec.ofNat 64 i) =
        marked.read8 (macTailStart s + BitVec.ofNat 64 i) := by
      rw [writes]
      exact read8_of_cell _ (writeWords_outside _ _ _ 2 _ apart)
    rw [unchanged]
    dsimp only [marked]
    have distinct (ne : i ≠ n) : macTailStart s + BitVec.ofNat 64 i ≠ macTailStart s + BitVec.ofNat 64 n := by
      intro eq
      have word : BitVec.ofNat 64 i = BitVec.ofNat 64 n := by simpa only [BitVec.add_right_inj] using eq
      have both := congrArg BitVec.toNat word
      have small := entry.short
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)] at both
      exact ne both
    by_cases input : i < n
    · rw [if_pos input, read8_write8, if_neg (distinct (by omega)), ← target, copyFacts.copied i input,
        macTailSource, source, initial]
      exact read8_of_cell _ (writeWords_outside _ _ _ 2 _ (entry.separate i input))
    · rw [if_neg input, read8_write8]
      by_cases mark : i = n
      · subst i
        simp [n]
      · rw [if_neg mark, if_neg (distinct mark), ← target]
        have bufferFrame := copyFacts.frame (ready.readReg64 .x13 + BitVec.ofNat 64 i) (by
          rw [address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          omega)
        rw [read8_of_cell _ bufferFrame, initial, target]
        exact zero_bytes _ _ _ inside
  · intro p outside
    have apart : 16 ≤ (p - macControl s.sp).toNat := by
      rw [controlBase, Crypto.HMACSHA256.copy_offset_distance _ _ 16 (Nat.le_trans (by decide : 16 ≤ 32) outside)]
      omega
    rw [writes, writeWords_outside _ _ _ 2 _ apart]
    dsimp only [marked]
    rw [cells_write8_outside]
    · rw [copyFacts.frame p (by rw [target]; have := entry.short; omega), initial]
      exact writeWords_outside _ _ _ 2 _ (Nat.le_trans (by decide : 16 ≤ 32) outside)
    · intro eq
      rw [eq, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := entry.short; omega)] at outside
      have := entry.short
      omega
  · rw [setup.decoded_events, copy.decoded_events, args.decoded_events, tailPreparationAt,
      mac_tail_setup_events s entry.aligned entry.low entry.high, mac_copy_events ready n grants (by rw [size]),
      mac_tail_marker_events copied writable low high, moved, stack, macTailSource, source, target, size,
      copyFacts.pc, size, if_neg (Nat.lt_irrefl _), moved, BitVec.add_assoc, copyFacts.stack, stack,
      dst, List.append_assoc]
    have markerCount : macTailCount copied = macTailCount s := (congrArg BitVec.toNat copyFacts.count).trans size
    rw [markerCount]
    rfl

end Crypto.Poly1305.ARM64
