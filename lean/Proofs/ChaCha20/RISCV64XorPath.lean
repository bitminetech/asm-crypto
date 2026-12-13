import Proofs.ChaCha20.RISCV64BlockScheduling
import Proofs.ChaCha20.RISCV64StreamResult

namespace Crypto.ChaCha20.RISCV64

open Crypto.RISCV64 (Addr CPU Instruction)
open Crypto.HMACSHA256.RISCV64 (setPC enteredFrame_pc)

def linkedDecode (off : Nat) : Option Op :=
  (decodeAt off).orElse fun _ => if xorOffset ≤ off then Crypto.Keccak256.instructionAt xorCode (off - xorOffset) else none

inductive LinkedPath (base : Addr) : CPU → List Op → CPU → Prop where
  | nil (s : CPU) : LinkedPath base s [] s
  | step {s out : CPU} {off : Nat} {op : Op} {tail : List Op}
      (pc : s.pc = atByte base off) (fits : off < 2 ^ 64)
      (decoded : linkedDecode off = some op)
      (rest : LinkedPath base (op.step s) tail out) : LinkedPath base s (op :: tail) out

theorem LinkedPath.append {base : Addr} {s t u : CPU} {a b : List Op}
    (first : LinkedPath base s a t) (rest : LinkedPath base t b u) : LinkedPath base s (a ++ b) u := by
  induction first with
  | nil => exact rest
  | step pc fits decoded _ ih => exact .step pc fits decoded (ih rest)

theorem AddressPath.linked {base : Addr} {s t : CPU} {ops : List Op}
    (path : AddressPath base s ops t) : LinkedPath base s ops t := by
  induction path with
  | nil => exact .nil _
  | step pc fits decoded _ ih => exact .step pc fits (by simp [linkedDecode, decoded]) ih

def linkedFragment : Nat → List Op → Bool
  | _, [] => true
  | off, op :: tail =>
    decide (linkedDecode off = some op ∧ off < 2 ^ 64) &&
      (tail.isEmpty || op.linear) && linkedFragment (off + op.width) tail

private theorem linear_next (op : Op) (straight : op.linear = true) (s : CPU) :
    (op.step s).pc = atByte s.pc op.width := by
  cases op with
  | addImmediateWord => rfl
  | core i =>
    cases i with
    | sub | lui => rfl
    | jal => contradiction
    | scalar i => exact i.linear_pc straight s

theorem linked_fragment {base : Addr} {off : Nat} {code : List Op} {s : CPU}
    (known : linkedFragment off code = true) (pc : s.pc = atByte base off) :
    LinkedPath base s code (execute code s) := by
  induction code generalizing off s with
  | nil => exact .nil s
  | cons op tail ih =>
    simp only [linkedFragment, Bool.and_eq_true, decide_eq_true_eq] at known
    refine .step pc known.1.1.2 known.1.1.1 ?_
    cases tail with
    | nil => exact .nil _
    | cons i rest =>
      have advance := linear_next op known.1.2 s
      rw [pc, atByte_add] at advance
      exact ih known.2 advance

def decisionPrefix := chooseChunk.take 4
def choiceTail (short : Bool) : List Op := if short then chooseChunk.drop 5 else chooseChunk.drop 4
def chunkChoice (s : CPU) : List Op := decisionPrefix ++ choiceTail (decide (remainingBytes s < 64))

def CopyWidth.guardOffset : CopyWidth → Nat
  | .word => xorBodyOffset + 0x4e
  | .byte => xorBodyOffset + 0x6e

def CopyWidth.bodyOffset : CopyWidth → Nat
  | .word => xorBodyOffset + 0x54
  | .byte => xorBodyOffset + 0x72

set_option maxRecDepth 32768 in
set_option maxHeartbeats 36000000 in
private theorem checked_fragments :
    linkedFragment xorBodyOffset xorEnter = true ∧
    linkedFragment (xorBodyOffset + 0x28) [inputGuard] = true ∧
    linkedFragment (xorBodyOffset + 0x2c) (blockArguments ++ [localBlockCall]) = true ∧
    linkedFragment (xorBodyOffset + 0x3a) decisionPrefix = true ∧
    linkedFragment (xorBodyOffset + 0x48) (choiceTail true) = true ∧
    linkedFragment (xorBodyOffset + 0x46) (choiceTail false) = true ∧
    linkedFragment (xorBodyOffset + 0x8c) xorReturn = true ∧
    (∀ w : CopyWidth,
      linkedFragment w.guardOffset w.guard = true ∧ linkedFragment w.bodyOffset w.copy = true) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro width
  cases width <;> decide +kernel

private theorem execute_append (a b : List Op) (s : CPU) :
    execute (a ++ b) s = execute b (execute a s) := by
  simp only [execute, List.foldl_append]

attribute [local irreducible] execute runCopy runChunks runBlock

theorem choice_run (s : CPU) :
    execute (chunkChoice s) s = prepareCopy s := by
  unfold chunkChoice prepareCopy
  rw [execute_append]
  dsimp only
  by_cases small : remainingBytes s < 64
  · rw [if_pos small, show decide (remainingBytes s < 64) = true by simp [small]]
    rfl
  · rw [if_neg small, show decide (remainingBytes s < 64) = false by simp [small]]
    rw [show choiceTail false = ((chooseChunk.drop 4).take 1) ++ chooseChunk.drop 5 from rfl, execute_append]
    rfl

theorem choice_has_no_data (s : CPU) : dataObservations (chunkChoice s) s = [] := by
  unfold chunkChoice
  cases decide (remainingBytes s < 64) <;> rfl

theorem decision_pc (s : CPU) :
    (execute decisionPrefix s).pc = s.pc + (if remainingBytes s < 64 then 14#64 else 12#64) := by
  unfold execute decisionPrefix chooseChunk
  simp (config := { decide := true }) [Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    xorScalar, xorMove, Crypto.RISCV64.Branch.taken, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.put,
    Crypto.RISCV64.CPU.reg, Vector.getElem_set, BitVec.ult, remainingBytes, BitVec.add_assoc]
  split <;> rfl

set_option maxRecDepth 8192 in
private theorem selection_path {base : Addr} {s : CPU} (pc : s.pc = atByte base (xorBodyOffset + 0x3a)) :
    LinkedPath base s (chunkChoice s) (prepareCopy s) := by
  have first := linked_fragment checked_fragments.2.2.2.1 pc
  have other := decision_pc s
  rw [pc] at other
  rw [← choice_run, chunkChoice, execute_append]
  have tail : LinkedPath base (execute decisionPrefix s) (choiceTail (decide (remainingBytes s < 64)))
      (execute (choiceTail (decide (remainingBytes s < 64))) (execute decisionPrefix s)) := by
    by_cases small : remainingBytes s < 64
    · rw [if_pos small] at other
      rw [show decide (remainingBytes s < 64) = true by simp [small]]
      exact linked_fragment checked_fragments.2.2.2.2.1
        (show (execute decisionPrefix s).pc = atByte base (xorBodyOffset + 0x48) by
          rw [other]; simp [atByte, BitVec.add_assoc, xorBodyOffset, xorOffset])
    · rw [if_neg small] at other
      rw [show decide (remainingBytes s < 64) = false by simp [small]]
      exact linked_fragment checked_fragments.2.2.2.2.2.1
        (show (execute decisionPrefix s).pc = atByte base (xorBodyOffset + 0x46) by
          rw [other]; simp [atByte, BitVec.add_assoc, xorBodyOffset, xorOffset])
  exact first.append tail

def copyPath (w : CopyWidth) : Nat → List Op
  | 0 => w.guard
  | n + 1 => w.guard ++ w.copy ++ copyPath w n

private theorem body_pc (w : CopyWidth) {base : Addr} {s : CPU} (pc : s.pc = atByte base w.guardOffset)
    (nonempty : w.bytes ≤ (leftInChunk s).toNat) :
    (execute w.guard s).pc = atByte base w.bodyOffset := by
  rw [(copy_guard w s).2.2.2.2.2.1, if_neg (by omega), pc]
  cases w <;> simp [atByte, CopyWidth.guardOffset, CopyWidth.bodyOffset, CopyWidth.copyDistance,
    xorBodyOffset, xorOffset, BitVec.add_assoc]

private theorem again_pc (w : CopyWidth) {base : Addr} {s : CPU} (pc : s.pc = atByte base w.bodyOffset) :
    (execute w.copy s).pc = atByte base w.guardOffset := by
  rw [(copy_step w s).2.2.2.2.2.1, pc]
  cases w <;> simp [atByte, CopyWidth.guardOffset, CopyWidth.bodyOffset, xorBodyOffset, xorOffset, BitVec.add_assoc]

set_option maxHeartbeats 6500000 in
theorem copy_path {base : Addr} (w : CopyWidth) (n extra : Nat) (s : CPU)
    (exactCount : (leftInChunk s).toNat = w.bytes * n + extra)
    (bounded : w.bytes * n + extra ≤ 64)
    (pc : s.pc = atByte base w.guardOffset) : LinkedPath base s (copyPath w n) (runCopy w n s) := by
  induction n generalizing s with
  | zero =>
    rw [copyPath, runCopy]
    exact linked_fragment (checked_fragments.2.2.2.2.2.2.2 w).1 pc
  | succ n ih =>
    let guarded := execute w.guard s
    let done := execute w.copy guarded
    have first := linked_fragment (checked_fragments.2.2.2.2.2.2.2 w).1 pc
    have atWork := body_pc w pc (by
      rw [exactCount, Nat.mul_succ]
      omega)
    have body := linked_fragment (checked_fragments.2.2.2.2.2.2.2 w).2 atWork
    have nextPC := again_pc w atWork
    have g := (copy_guard w s).2.2.2.2.1
    have more := (copy_step w guarded).2.2.2.2.1
    change leftInChunk guarded = leftInChunk s at g
    change leftInChunk done = _ at more
    have remain : (leftInChunk done).toNat = w.bytes * n + extra := by
      rw [more, g, BitVec.toNat_sub, BitVec.toNat_ofNat, exactCount, Nat.mul_succ]
      have small : w.bytes < 2 ^ 64 := by cases w <;> decide
      rw [Nat.mod_eq_of_lt small]
      have total : 2 ^ 64 - w.bytes + (w.bytes * n + w.bytes + extra) =
          w.bytes * n + extra + 2 ^ 64 := by omega
      rw [total, Nat.add_mod_right, Nat.mod_eq_of_lt (by rw [Nat.mul_succ] at bounded; omega)]
    rw [copyPath, runCopy]
    exact (first.append body).append (ih done remain (by rw [Nat.mul_succ] at bounded; omega) nextPC)

def iterationPath (s : CPU) : List Op :=
  (blockArguments ++ [localBlockCall]) ++ blockPath ++ chunkChoice (nestedBlock s) ++
    (copyPath .word (chunkLength s / 8) ++ copyPath .byte (chunkLength s % 8))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6500000 in
theorem iteration_path {base : Addr} {s : CPU} (entry : IterationEntry s)
    (pc : s.pc = atByte base (xorBodyOffset + 0x2c)) :
    LinkedPath base s (iterationPath s) (runIteration s) := by
  have begin := linked_fragment checked_fragments.2.2.1 pc
  change LinkedPath base s (blockArguments ++ [localBlockCall]) (enterBlock s) at begin
  have before : (enterBlock s).pc = base := by
    rw [call_effect, callArguments]
    change s.pc - 1030#64 = base
    rw [pc]
    simp [atByte, xorBodyOffset, xorOffset, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have block := (block_path _ before).linked
  let padded := nestedBlock s
  let prep := prepareCopy padded
  have proof := nested_effect s entry.block
  have selected := choice_effect padded
  have atSelect : padded.pc = atByte base (xorBodyOffset + 0x3a) := by
    rw [proof.pc, pc]
    simp [atByte, xorBodyOffset, xorOffset, BitVec.add_assoc]
  have select := selection_path atSelect
  have atWords : prep.pc = atByte base CopyWidth.word.guardOffset := by
    rw [selected.pc, atSelect]
    simp [atByte, CopyWidth.guardOffset, xorBodyOffset, xorOffset, BitVec.add_assoc]
  have beforeCount : remainingBytes padded = remainingBytes s := by
    exact congrArg BitVec.toNat (proof.saves 6 (by decide))
  have size : (leftInChunk prep).toNat = chunkLength s := by
    rw [selected.chunk, beforeCount]
    rfl
  let length := chunkLength s
  have fit : length ≤ 64 := Nat.min_le_left _ _
  have count : (leftInChunk prep).toNat = CopyWidth.word.bytes * (length / 8) + length % 8 := by
    rw [size]
    change length = 8 * (length / 8) + length % 8
    omega
  have words := copy_path .word (length / 8) (length % 8) prep count (by rw [← count, size]; exact fit) atWords
  let mid := runCopy .word (length / 8) prep
  have bounds : (leftInChunk mid).toNat = length % 8 ∧ mid.pc = atByte base CopyWidth.byte.guardOffset := by
    have admissible : ChunkCopyEntry length prep := by
      -- Byte addresses are kept by the nested call and the width selection.
      have m := nested_effect s entry.block
      have k (r : Fin 12) := m.saves r.val r.isLt
      refine ⟨size, fit, ?_, ?_⟩
      · intro i hi j hj
        rw [selected.source, selected.target, show source padded = source s from k 4,
          show target padded = target s from k 5]
        exact entry.sourceSeparate _ hi _ hj
      · intro i hi j hj
        rw [selected.stream, m.stack, selected.target, show target padded = target s from k 5]
        exact entry.streamSeparate _ hi _ hj
    have run := copy_loop .word (length / 8) (length % 8) prep
      ⟨count, by change _ < 8; omega,
        fun i hi j hj => admissible.sourceSeparate i (by change i < 8 * (length / 8) at hi; omega)
          j (by change j < 8 * (length / 8) at hj; omega),
        fun i hi j hj => admissible.streamSeparate i (by change i < 8 * (length / 8) at hi; omega)
          j (by change j < 8 * (length / 8) at hj; omega)⟩
    refine ⟨run.rest, ?_⟩
    rw [run.pc, atWords]
    simp [atByte, CopyWidth.guardOffset, CopyWidth.exitDistance, xorBodyOffset, xorOffset, BitVec.add_assoc]
  have bytes := copy_path .byte (length % 8) 0 mid (by
      simpa only [CopyWidth.bytes, Nat.one_mul, Nat.add_zero] using bounds.1)
    (by change 1 * (length % 8) + 0 ≤ 64; omega) bounds.2
  exact ((begin.append block).append select).append (words.append bytes)

def chunksPath : Nat → CPU → List Op
  | 0, _ => [inputGuard]
  | n + 1, s =>
    let ready := execute [inputGuard] s
    [inputGuard] ++ iterationPath ready ++ chunksPath n (runIteration ready)

private theorem pc_only_entry (s : CPU) (address : Addr) (entry : StreamEntry s)
    (align : address.toNat % 2 = 0) : StreamEntry (setPC s address) :=
  ⟨⟨align, entry.nested.keyScratch, entry.nested.nonceScratch, entry.nested.keyFrame,
    entry.nested.nonceFrame, entry.nested.keyCounter, entry.nested.nonceCounter⟩, entry.sourceStable, entry.targetStable, entry.sourceTarget,
    entry.keyTarget, entry.nonceTarget⟩

private theorem even_site {base : Addr} (aligned : base.toNat % 2 = 0) {whereAt : Nat} (even : whereAt % 2 = 0) :
    (atByte base whereAt).toNat % 2 = 0 := by
  rw [atByte, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5400000 in
theorem chunks_path {base : Addr} (aligned : base.toNat % 2 = 0) (n : Nat) (s : CPU)
    (entry : StreamEntry s) (fuel : n = (remainingBytes s + 63) / 64)
    (pc : s.pc = atByte base (xorBodyOffset + 0x28)) :
    LinkedPath base s (chunksPath n s) (runChunks n s) := by
  induction n generalizing s with
  | zero =>
    rw [chunksPath, runChunks]
    exact linked_fragment checked_fragments.2.1 pc
  | succ n ih =>
    let ready := execute [inputGuard] s
    let done := runIteration ready
    have start := linked_fragment checked_fragments.2.1 pc
    have nonempty : remainingBytes s > 0 := by omega
    have branch : s.reg 22#5 ≠ 0 := by intro empty; simp [remainingBytes, empty] at nonempty
    have motion : ready = setPC s (s.pc + 4#64) := by
      change execute [inputGuard] s = _
      rw [input_guard, if_neg branch]
    have onBody : ready.pc = atByte base (xorBodyOffset + 0x2c) := by
      rw [motion]
      change s.pc + 4#64 = _
      rw [pc]
      simp [atByte, xorBodyOffset, xorOffset, BitVec.add_assoc]
    have readyAlign : ready.pc.toNat % 2 = 0 := by rw [onBody]; exact even_site aligned (by decide)
    have readyEntry : StreamEntry ready := by
      rw [motion] at readyAlign ⊢
      exact pc_only_entry s _ entry readyAlign
    have chunk := copy_entry readyEntry
    have work := iteration_path chunk onBody
    have effect := iteration_effect ready chunk
    have atGuard : done.pc = atByte base (xorBodyOffset + 0x28) := by
      rw [effect.pc, onBody]
      simp [atByte, xorBodyOffset, xorOffset, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    have doneAlign : done.pc.toNat % 2 = 0 := by rw [atGuard]; exact even_site aligned (by decide)
    have next := advance readyEntry effect doneAlign
    have sameCount : remainingBytes ready = remainingBytes s := by rw [motion]; rfl
    have rest : n = (remainingBytes done + 63) / 64 := by
      rw [effect.remaining, chunkLength, sameCount]
      by_cases small : remainingBytes s ≤ 64
      · rw [Nat.min_eq_right small]
        omega
      · rw [Nat.min_eq_left (by omega)]
        omega
    have tail := ih done next rest atGuard
    rw [chunksPath, runChunks]
    exact (start.append work).append tail

def xorPath (s : CPU) : List Op :=
  let ready := streamSetup s
  xorEnter ++ chunksPath ((remainingBytes ready + 63) / 64) ready ++ xorReturn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6200000 in
theorem xor_path {base : Addr} (s : CPU) (entry : XorEntry s) (aligned : base.toNat % 2 = 0)
    (pc : s.pc = atByte base xorBodyOffset) : LinkedPath base s (xorPath s) (runXor s) := by
  let ready := streamSetup s
  let fuel := (remainingBytes ready + 63) / 64
  let done := runChunks fuel ready
  have first := linked_fragment checked_fragments.1 pc
  have enter : execute xorEnter s = ready := enter_effect s
  rw [enter] at first
  have after : ready.pc = atByte base (xorBodyOffset + 0x28) := by
    change (execute inputSetup (Crypto.HMACSHA256.RISCV64.enteredFrame .entry s)).pc = _
    rw [setup_effect]
    change (Crypto.HMACSHA256.RISCV64.enteredFrame .entry s).pc + 12#64 = _
    rw [enteredFrame_pc, pc]
    simp [atByte, xorBodyOffset, xorOffset, BitVec.add_assoc]
  have work := chunks_path aligned fuel ready entry.stream rfl after
  have outcome := stream_body fuel ready rfl entry.stream
  have closed : done.pc = atByte base (xorBodyOffset + 0x8c) := by
    rw [outcome.pc, after]
    simp [atByte, xorBodyOffset, xorOffset, BitVec.add_assoc]
  have ending := linked_fragment checked_fragments.2.2.2.2.2.2.1 closed
  rw [runXor, enter]
  exact (first.append work).append ending

end Crypto.ChaCha20.RISCV64
