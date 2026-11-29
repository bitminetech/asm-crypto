import Proofs.Keccak256.RISCV64StageGrants

namespace Crypto.Keccak256.RISCV64

open Crypto.RISCV64 (Addr Access CPU)
open EthLib.Cryptography.Hash.Keccak

def linearPrefix : List Op → Bool
  | [] => true
  | op :: tail => (tail.isEmpty || op.linear) && linearPrefix tail

private theorem operand_count_fixed (op : Op) (s t : CPU) :
    (op.dataOperands s).length = (op.dataOperands t).length := by
  cases op with
  | xorImmediate => rfl
  | core inner =>
    cases inner with
    | scalar i => rcases i with ⟨op, width⟩; cases op <;> rfl
    | _ => rfl

theorem linear_observations (code : List Op) (s t : CPU) (linear : linearPrefix code = true)
    (pc : s.pc = t.pc) (data : dataTrace code s = dataTrace code t) :
    observations code s = observations code t := by
  induction code generalizing s t with
  | nil => rfl
  | cons op tail ih =>
    change op.dataOperands s ++ dataTrace tail (op.step s) =
      op.dataOperands t ++ dataTrace tail (op.step t) at data
    obtain ⟨head, rest⟩ := List.append_inj data (operand_count_fixed op s t)
    have first : op.observations s = op.observations t := by
      rw [op.observes_fetch_and_data, op.observes_fetch_and_data, head, pc]
    cases tail with
    | nil => simpa only [observations, List.append_nil] using first
    | cons next tail =>
      change ((false || op.linear) && linearPrefix (next :: tail)) = true at linear
      have checks := Bool.and_eq_true_iff.mp linear
      have step : (op.step s).pc = (op.step t).pc := by rw [Op.linear_pc checks.1, Op.linear_pc checks.1, pc]
      exact congrArg₂ List.append first (ih _ _ checks.2 step rest)

set_option maxRecDepth 8192 in
private theorem finish_round_public (s t : CPU) (pc : s.pc = t.pc) :
    observations finishRound s = observations finishRound t := by
  have data (cpu : CPU) : dataTrace finishRound cpu = [] := by
    simp only [finishRound, dataTrace, Op.dataOperands, Crypto.RISCV64.Op.accesses, List.nil_append]
  exact linear_observations finishRound s t (by decide +kernel) pc ((data s).trans (data t).symm)

theorem round_iteration_public {base frame table : Addr} {code : List Op}
    (identified : roundCode = some code) (remaining index : Nat) (s t : CPU) (within : index < ROUNDS)
    (left : PermutationEntry base frame table s index (remaining + 1))
    (right : PermutationEntry base frame table t index (remaining + 1)) :
    observations (code ++ finishRound) s = observations (code ++ finishRound) t := by
  let i : Fin ROUNDS := ⟨index, within⟩
  have readyLeft : RoundTable s frame (wordAddress table index) RC[i] :=
    ⟨left.stack, left.constants, left.tableWords i, left.tableDisjoint i⟩
  have readyRight : RoundTable t frame (wordAddress table index) RC[i] :=
    ⟨right.stack, right.constants, right.tableWords i, right.tableDisjoint i⟩
  have pc := left.pc.trans right.pc.symm
  have head := native_round_public identified i readyLeft readyRight pc
  have span := round_span
  rw [identified] at span
  have linear : code.all Op.linear = true := congrArg Prod.fst span
  have latchPC : (runRoundCode code s).pc = (runRoundCode code t).pc := by
    rw [runRoundCode_pc _ _ linear, runRoundCode_pc _ _ linear, pc]
  rw [observations_append, observations_append, head, finish_round_public _ _ latchPC]

set_option maxRecDepth 8192 in
theorem permutation_public {base frame table : Addr} {code : List Op} (identified : roundCode = some code)
    (remaining index : Nat) (s t : CPU) (bound : index + remaining ≤ ROUNDS)
    (left : PermutationEntry base frame table s index remaining)
    (right : PermutationEntry base frame table t index remaining) :
    observations (permutationCode code remaining) s = observations (permutationCode code remaining) t := by
  induction remaining generalizing s t index with
  | zero => rfl
  | succ remaining ih =>
    obtain ⟨_, sNext, _, _⟩ := permutation_step identified remaining index s bound left
    obtain ⟨_, tNext, _, _⟩ := permutation_step identified remaining index t bound right
    have head := round_iteration_public identified remaining index s t (by omega) left right
    have rest := ih (index + 1) _ _ (by omega) sNext tNext
    simpa only [permutationCode, observations_append] using congrArg₂ List.append head rest

theorem zeros_public (buffer : ZeroBuffer) (base : Addr) (s t : CPU)
    (left : ZeroReady buffer base s 0) (right : ZeroReady buffer base t 0)
    (address : buffer.address s = buffer.address t) (n : Nat) (within : n ≤ buffer.words) :
    observations (zeroPrefix buffer n) s = observations (zeroPrefix buffer n) t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let leftMid := runRoundCode (zeroPrefix buffer n) s
    let rightMid := runRoundCode (zeroPrefix buffer n) t
    obtain ⟨sMid, sAddress, _, _⟩ := zero_prefix buffer base s left n (by omega)
    obtain ⟨tMid, tAddress, _, _⟩ := zero_prefix buffer base t right n (by omega)
    have pc := sMid.pc.trans tMid.pc.symm
    have first := zero_cycle_data buffer leftMid n sMid.indexAt
    have second := zero_cycle_data buffer rightMid n tMid.indexAt
    have data : dataTrace buffer.code leftMid = dataTrace buffer.code rightMid := by
      rw [first, second, sAddress, tAddress, address]
    have linear : linearPrefix buffer.code = true := by cases buffer <;> decide +kernel
    have cycle := linear_observations buffer.code leftMid rightMid linear pc data
    rw [zeroPrefix, observations_append, observations_append, ih (by omega), cycle]

theorem absorptions_public (base : Addr) (s t : CPU)
    (sPC : s.pc = base + 0x8c#64) (tPC : t.pc = base + 0x8c#64)
    (sIndex : s.reg 5#5 = 0#64) (tIndex : t.reg 5#5 = 0#64)
    (sRate : s.reg 28#5 = 136#64) (tRate : t.reg 28#5 = 136#64)
    (sApart : ∀ i < 17, ∀ j : Fin 8, 136 ≤ (wordAddress (s.reg 7#5) i + BitVec.ofNat 64 j.val - s.reg 2#5).toNat)
    (tApart : ∀ i < 17, ∀ j : Fin 8, 136 ≤ (wordAddress (t.reg 7#5) i + BitVec.ofNat 64 j.val - t.reg 2#5).toNat)
    (stack : s.reg 2#5 = t.reg 2#5) (input : s.reg 7#5 = t.reg 7#5) (n : Nat) (within : n ≤ 17) :
    observations (absorbPrefix n) s = observations (absorbPrefix n) t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let a := runRoundCode (absorbPrefix n) s
    let b := runRoundCode (absorbPrefix n) t
    have left : AbsorbState base s a n := absorb_prefix base s sPC sIndex sRate sApart n (by omega)
    have right : AbsorbState base t b n := absorb_prefix base t tPC tIndex tRate tApart n (by omega)
    have data : dataTrace absorbCycle a = dataTrace absorbCycle b := by
      rw [absorb_cycle_data a n left.index, absorb_cycle_data b n right.index,
        left.source, right.source, left.stack, right.stack, input, stack]
    have compare := linear_observations absorbCycle a b (by decide +kernel) (left.pc.trans right.pc.symm) data
    rw [absorbPrefix, observations_append, observations_append, ih (by omega), compare]

set_option maxRecDepth 8192 in
theorem block_public {base : Addr} {code : List Op} (identified : roundCode = some code)
    (s t : CPU) (blockS blockT : Nat → UInt64) (count : Nat) (last : Bool)
    (left : BlockEntry base s blockS count last) (right : BlockEntry base t blockT count last)
    (stack : s.reg 2#5 = t.reg 2#5) (input : s.reg 7#5 = t.reg 7#5) :
    observations (blockCode code) s = observations (blockCode code) t := by
  obtain ⟨_, _, l⟩ := run_block identified s blockS count last left
  obtain ⟨_, _, r⟩ := run_block identified t blockT count last right
  have hd := linear_observations [absorbSetup] s t rfl (left.pc.trans right.pc.symm) rfl
  have ready (cpu : CPU) : runRoundCode [absorbSetup] cpu = absorbSetup.step cpu := rfl
  have apartS (i : Nat) (hi : i < 17) (j : Fin 8) :
      136 ≤ (wordAddress ((absorbSetup.step s).reg 7#5) i + BitVec.ofNat 64 j.val -
        (absorbSetup.step s).reg 2#5).toNat := by
    rw [l.absorbSource, l.absorbStack]
    exact left.separated i hi j
  have apartT (i : Nat) (hi : i < 17) (j : Fin 8) :
      136 ≤ (wordAddress ((absorbSetup.step t).reg 7#5) i + BitVec.ofNat 64 j.val -
        (absorbSetup.step t).reg 2#5).toNat := by
    rw [r.absorbSource, r.absorbStack]
    exact right.separated i hi j
  have absorbed := absorptions_public base _ _ l.absorbPC r.absorbPC l.absorbIndex r.absorbIndex
    l.absorbRate r.absorbRate apartS apartT (l.absorbStack.trans (stack.trans r.absorbStack.symm))
    (l.absorbSource.trans (input.trans r.absorbSource.symm)) 17 (by decide)
  have absorbPC (cpu : CPU) (a : BlockStages base cpu)
      (apart : ∀ i < 17, ∀ j : Fin 8, 136 ≤ (wordAddress ((absorbSetup.step cpu).reg 7#5) i +
        BitVec.ofNat 64 j.val - (absorbSetup.step cpu).reg 2#5).toNat) :
      (afterAbsorb cpu).pc = base + 0xaa#64 :=
    (absorb_prefix base _ a.absorbPC a.absorbIndex a.absorbRate apart 17 (by decide)).pc
  have prep := linear_observations preparePermutation (afterAbsorb s) (afterAbsorb t) (by decide)
    ((absorbPC s l apartS).trans (absorbPC t r apartT).symm) (by
      rw [prep_data, prep_data, l.absorbedStack, r.absorbedStack, stack])
  have rReady : PermutationEntry base (s.reg 2#5) (base + 0x560#64) (permutationStart t) 0 24 :=
    stack.symm ▸ r.ready
  have rounds := permutation_public identified 24 0 (permutationStart s) (permutationStart t)
    (by decide) l.ready rReady
  obtain ⟨_, leftFinal, _, _⟩ := run_permutation identified 24 0 (permutationStart s) (by decide) l.ready
  obtain ⟨_, rightFinal, _, _⟩ := run_permutation identified 24 0 (permutationStart t) (by decide) r.ready
  have latch := linear_observations afterBlock _ _ (by decide) (leftFinal.pc.trans rightFinal.pc.symm) (by
    rw [after_block_data, after_block_data, leftFinal.stack, rightFinal.stack, stack])
  simp only [permutationStart, afterAbsorb] at prep rounds latch
  simp only [blockCode, observations_append, runRoundCode_append, ready, hd, absorbed, prep, rounds, latch]

theorem initialization_public {base : Addr} (s t : CPU) (m n : Crypto.Reference.ByteList)
    (left : CallEntry base s m) (right : CallEntry base t n)
    (stack : s.reg 2#5 = t.reg 2#5) (input : s.reg 10#5 = t.reg 10#5) :
    observations initializationCode s = observations initializationCode t := by
  have frame : frameBase s = frameBase t := by unfold frameBase; rw [stack]
  have head := linear_observations entryCode s t (by decide) (left.pc.trans right.pc.symm) (by
    rw [entry_data, entry_data, frame, input])
  obtain ⟨pcS, spS, cursorS, _⟩ := entry_effect base s left.pc (entry_metadata_disjoint s m left)
  obtain ⟨pcT, spT, cursorT, _⟩ := entry_effect base t right.pc (entry_metadata_disjoint t n right)
  have readyS : ZeroReady .state base (runRoundCode entryCode s) 0 := ⟨pcS, cursorS, trivial⟩
  have readyT : ZeroReady .state base (runRoundCode entryCode t) 0 := ⟨pcT, cursorT, trivial⟩
  have rest := zeros_public .state base _ _ readyS readyT (spS.trans (frame.trans spT.symm)) 25 (by decide)
  simp only [initializationCode, observations_append, head, rest]

theorem guard_public {base frame input digest : Addr} (s t : CPU) (m n : ByteArray) (k : Nat)
    (left : FullBlockEntry base frame input digest m s k) (right : FullBlockEntry base frame input digest n t k) :
    observations blockGuard s = observations blockGuard t :=
  linear_observations blockGuard s t (by decide) (left.pc.trans right.pc.symm) (by
    rw [guard_data, guard_data, left.stack, right.stack])

theorem full_blocks_public {base frame input digest : Addr} {code : List Op} (identified : roundCode = some code)
    (s t : CPU) (m n : ByteArray) (mFits : m.size < 2^64) (nFits : n.size < 2^64) (same : m.size = n.size)
    (left : FullBlockEntry base frame input digest m s 0) (right : FullBlockEntry base frame input digest n t 0)
    (k : Nat) (limit : k ≤ m.size / RATE_256) :
    observations (fullBlocksCode code k) s = observations (fullBlocksCode code k) t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have capS : RATE_256 * (k + 1) ≤ m.size := by
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le (by decide : 0 < RATE_256)).mp limit
    have capT : RATE_256 * (k + 1) ≤ n.size := same ▸ capS
    let a := runRoundCode (fullBlocksCode code k) s
    let b := runRoundCode (fullBlocksCode code k) t
    obtain ⟨atS, _, _⟩ := run_full_blocks identified s m mFits left k (by omega)
    obtain ⟨atT, _, _⟩ := run_full_blocks identified t n nFits right k (by rw [← same]; omega)
    have guard := guard_public a b m n k atS atT
    obtain ⟨_, _, _, sReady⟩ := run_full_block identified a m mFits k capS atS
    obtain ⟨_, _, _, tReady⟩ := run_full_block identified b n nFits k capT atT
    have rightCount : BlockEntry base (runRoundCode blockGuard b)
        (fun lane => Internal.laneAt n (RATE_256 * k + 8 * lane)) (m.size - RATE_256 * k) false := by
      rw [same]
      exact tReady.entry
    have block := block_public identified _ _ _ _ _ false sReady.entry rightCount
      (sReady.stack.trans tReady.stack.symm) (sReady.source.trans tReady.source.symm)
    rw [fullBlocksCode, observations_append, observations_append, ih (by omega)]
    change _ ++ observations (fullBlockCode code) a = _ ++ observations (fullBlockCode code) b
    rw [fullBlockCode, observations_append, observations_append, guard, block]


private theorem copy_prefix_public (base : Addr) (s t : CPU) (n : Nat) (short : n < 136)
    (spc : s.pc = base + 0x4a#64) (tpc : t.pc = base + 0x4a#64)
    (si : s.reg 5#5 = 0#64) (ti : t.reg 5#5 = 0#64) (sl : s.reg 6#5 = BitVec.ofNat 64 n)
    (tl : t.reg 6#5 = BitVec.ofNat 64 n)
    (sa : ∀ i < n, 136 ≤ (s.reg 7#5 + BitVec.ofNat 64 i - s.reg 29#5).toNat)
    (ta : ∀ i < n, 136 ≤ (t.reg 7#5 + BitVec.ofNat 64 i - t.reg 29#5).toNat)
    (source : s.reg 7#5 = t.reg 7#5) (buffer : s.reg 29#5 = t.reg 29#5)
    (k : Nat) (fit : k ≤ n) : observations (copyPrefix k) s = observations (copyPrefix k) t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let a := runRoundCode (copyPrefix k) s
    let b := runRoundCode (copyPrefix k) t
    have l : CopyState base s a k n := copy_prefix base s n short spc si sl sa k (by omega)
    have r : CopyState base t b k n := copy_prefix base t n short tpc ti tl ta k (by omega)
    have data : dataTrace copyCycle a = dataTrace copyCycle b := by
      rw [copy_cycle_data a l.index, copy_cycle_data b r.index, l.source, r.source, l.buffer, r.buffer, source, buffer]
    have pc := l.pc.trans r.pc.symm
    have take : (copyGuard.step a).pc = (copyGuard.step b).pc := by
      simp [copyGuard, Op.step, HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
        pc, l.index, r.index, l.limit, r.limit, Crypto.RISCV64.CPU.advance]
      split <;> rfl
    have guard := linear_observations [copyGuard] a b rfl pc rfl
    have bodyData : dataTrace copyBody (copyGuard.step a) = dataTrace copyBody (copyGuard.step b) := data
    have body := linear_observations copyBody _ _ (by decide) take bodyData
    have loop : observations copyCycle a = observations copyCycle b := by
      change observations ([copyGuard] ++ copyBody) a = observations ([copyGuard] ++ copyBody) b
      rw [observations_append, observations_append, guard]
      exact congrArg (_ ++ ·) body
    rw [copyPrefix, observations_append, observations_append, ih (by omega), loop]

private theorem no_data_step_public (op : Op) (s t : CPU) (pc : s.pc = t.pc)
    (onlyFetch : ∀ cpu, op.dataOperands cpu = []) :
    observations [op] s = observations [op] t := by
  simp only [observations, List.append_nil, op.observes_fetch_and_data, onlyFetch, pc]

private theorem tail_copy_setup_public (s t : CPU) (pc : s.pc = t.pc) :
    observations [tailCopySetup] s = observations [tailCopySetup] t :=
  no_data_step_public tailCopySetup s t pc (fun _ => rfl)

private theorem copy_guard_public (s t : CPU) (pc : s.pc = t.pc) :
    observations [copyGuard] s = observations [copyGuard] t :=
  no_data_step_public copyGuard s t pc (fun _ => rfl)

private theorem tail_zeros_public {base : Addr} (s t : CPU)
    (left : ZeroReady .tail base s 0) (right : ZeroReady .tail base t 0)
    (same : ZeroBuffer.tail.address s = ZeroBuffer.tail.address t) :
    observations (zeroPrefix .tail 17) s = observations (zeroPrefix .tail 17) t :=
  zeros_public .tail base s t left right same 17 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7500000 in
theorem tail_public {base : Addr} (s t : CPU) (m n : ByteArray) (same : m.size = n.size)
    (left : TailEntry base s m) (right : TailEntry base t n)
    (stack : s.reg 2#5 = t.reg 2#5) (source : s.reg 7#5 = t.reg 7#5) :
    observations (tailCode (m.size % RATE_256)) s = observations (tailCode (m.size % RATE_256)) t := by
  let rem := m.size % RATE_256
  have short : rem < 136 := Nat.mod_lt _ (by decide)
  obtain ⟨_, _, l⟩ := prepare_tail s m left
  obtain ⟨_, _, rRaw⟩ := prepare_tail t n right
  have r : TailStages base t rem := by
    dsimp [rem]
    rw [same]
    exact rRaw
  have scratch : scratchAddress s = scratchAddress t := by simp only [scratchAddress, stack]
  have setupData (cpu : CPU) : dataTrace tailSetup cpu = [] := by
    simp only [tailSetup, dataTrace, Op.dataOperands, Crypto.RISCV64.Op.accesses, List.nil_append]
  have begin := linear_observations tailSetup s t (by decide +kernel) (left.pc.trans right.pc.symm)
    ((setupData s).trans (setupData t).symm)
  have sameBuffer : ZeroBuffer.tail.address (tailInitial s) = ZeroBuffer.tail.address (tailInitial t) :=
    l.zeroBuffer.trans (scratch.trans r.zeroBuffer.symm)
  have cleared := tail_zeros_public (tailInitial s) (tailInitial t) l.zeroReady r.zeroReady sameBuffer
  let clearS := runRoundCode (zeroPrefix .tail 17) (tailInitial s)
  let clearT := runRoundCode (zeroPrefix .tail 17) (tailInitial t)
  have clearPC : clearS.pc = clearT.pc := l.clearedPC.trans r.clearedPC.symm
  have beginCopy := tail_copy_setup_public clearS clearT clearPC
  have sa : ∀ i < rem, 136 ≤ ((tailCopyStart s).reg 7#5 + BitVec.ofNat 64 i - (tailCopyStart s).reg 29#5).toNat := by
    rw [l.copyFrom, l.copyBuffer]
    exact left.apart
  have ta : ∀ i < rem, 136 ≤ ((tailCopyStart t).reg 7#5 + BitVec.ofNat 64 i - (tailCopyStart t).reg 29#5).toNat := by
    rw [r.copyFrom, r.copyBuffer]
    simpa only [rem, same] using right.apart
  have copied := copy_prefix_public base (tailCopyStart s) (tailCopyStart t) rem short l.copyPC r.copyPC
    l.copyIndex r.copyIndex l.copySize r.copySize sa ta (l.copyFrom.trans (source.trans r.copyFrom.symm))
    (l.copyBuffer.trans (scratch.trans r.copyBuffer.symm)) rem (Nat.le_refl _)
  have lp := copy_prefix base _ rem short l.copyPC l.copyIndex l.copySize sa rem (Nat.le_refl _)
  have rp := copy_prefix base _ rem short r.copyPC r.copyIndex r.copySize ta rem (Nat.le_refl _)
  have guard := copy_guard_public (runRoundCode (copyPrefix rem) (tailCopyStart s))
    (runRoundCode (copyPrefix rem) (tailCopyStart t)) (lp.pc.trans rp.pc.symm)
  have pad := linear_observations paddingCode (tailFilled s rem) (tailFilled t rem) (by decide)
    (l.filledPC.trans r.filledPC.symm) (by
      rw [padding_data _ rem l.copiedSize, padding_data _ rem r.copiedSize, l.copiedBuffer, r.copiedBuffer,
        l.copiedFrame, r.copiedFrame, scratch, stack])
  have one (cpu : CPU) : runRoundCode [tailCopySetup] cpu = tailCopySetup.step cpu := rfl
  have first (cpu : CPU) : runRoundCode tailSetup cpu = tailInitial cpu := rfl
  have copy (cpu : CPU) : tailCopySetup.step (runRoundCode (zeroPrefix .tail 17) (tailInitial cpu)) = tailCopyStart cpu := rfl
  have filled (cpu : CPU) : runRoundCode [copyGuard] (runRoundCode (copyPrefix rem) (tailCopyStart cpu)) =
      tailFilled cpu rem := (runRoundCode_append _ _ _).symm
  dsimp only [clearS, clearT] at beginCopy
  change observations (tailCode rem) s = observations (tailCode rem) t
  simp only [tailCode, observations_append, runRoundCode_append, one, first, copy, filled,
    begin, cleared, beginCopy, copied, guard, pad]


theorem final_public {base frame input digest : Addr} {code : List Op} (identified : roundCode = some code)
    (s t : CPU) (m n : ByteArray) (same : m.size = n.size)
    (left : FullBlockEntry base frame input digest m s (m.size / RATE_256))
    (right : FullBlockEntry base frame input digest n t (n.size / RATE_256)) :
    observations (finalBlockCode code (m.size % RATE_256)) s =
      observations (finalBlockCode code (n.size % RATE_256)) t := by
  let rem := m.size % RATE_256
  have sharedN : n.size % RATE_256 = rem := by simp [rem, same]
  have first := guard_public s t m n (m.size / RATE_256) left (by rw [same]; exact right)
  obtain ⟨_, _, l⟩ := run_final_block identified s m left
  obtain ⟨_, _, r⟩ := run_final_block identified t n right
  have src : (runRoundCode blockGuard s).reg 7#5 = (runRoundCode blockGuard t).reg 7#5 := by
    rw [l.tailSource, r.tailSource, same]
  have tail := tail_public _ _ m n same l.tail r.tail (l.tailStack.trans r.tailStack.symm) src
  have last := block_public identified _ _ (finalLane m) (finalLane n) 136 true l.block r.block
    (l.blockStack.trans r.blockStack.symm) (l.blockSource.trans r.blockSource.symm)
  unfold finalPrepared at last
  dsimp only [rem] at sharedN
  rw [sharedN] at last
  rw [sharedN]
  simp only [finalBlockCode, observations_append, runRoundCode_append, first, tail, last]

structure SamePublicCall (s t : CPU) (m n : Crypto.Reference.ByteList) : Prop where
  stack : s.reg 2#5 = t.reg 2#5
  input : s.reg 10#5 = t.reg 10#5
  output : s.reg 11#5 = t.reg 11#5
  link : s.reg 1#5 = t.reg 1#5
  offset : m.offset = n.offset
  count : m.bytes.size = n.bytes.size

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem call_public {base : Addr} {code : List Op} (identified : roundCode = some code)
    (s t : CPU) (m n : Crypto.Reference.ByteList)
    (left : CallEntry base s m) (right : CallEntry base t n) (same : SamePublicCall s t m n) :
    observations (callCode code m.bytes) s = observations (callCode code n.bytes) t := by
  have frame : frameBase s = frameBase t := by unfold frameBase; rw [same.stack]
  have payload : payloadStart s m = payloadStart t n := by unfold payloadStart; rw [same.input, same.offset]
  have init := initialization_public s t m n left right same.stack same.input
  obtain ⟨l, _, _⟩ := initialize_call s m left
  obtain ⟨other, _, _⟩ := initialize_call t n right
  have r : FullBlockEntry base (frameBase s) (payloadStart s m) (s.reg 11#5) n.bytes
      (runRoundCode initializationCode t) 0 := by
    rw [frame, payload, same.output]
    exact other
  let k := m.bytes.size / RATE_256
  have boundT : k ≤ n.bytes.size / RATE_256 := by simp [k, same.count]
  have loops := full_blocks_public identified _ _ m.bytes n.bytes left.fits right.fits same.count
    l r k (Nat.le_refl _)
  obtain ⟨atS, _, _⟩ := run_full_blocks identified _ m.bytes left.fits l k (Nat.le_refl _)
  obtain ⟨atT, _, _⟩ := run_full_blocks identified _ n.bytes right.fits r k boundT
  have indexT : n.bytes.size / RATE_256 = k := by simp [k, same.count]
  have waitT : FullBlockEntry base (frameBase s) (payloadStart s m) (s.reg 11#5) n.bytes
      (runRoundCode (fullBlocksCode code k) (runRoundCode initializationCode t)) (n.bytes.size / RATE_256) := by
    rw [indexT]
    exact atT
  have final := final_public identified _ _ m.bytes n.bytes same.count atS waitT
  obtain ⟨doneS, _, _⟩ := run_final_block identified _ m.bytes atS
  obtain ⟨doneT, _, _⟩ := run_final_block identified _ n.bytes waitT
  have finish := linear_observations returnCode _ _ (by decide +kernel) (doneS.pc.trans doneT.pc.symm) (by
    rw [return_data, return_data]
    rw [doneS.stack, doneT.stack, show wordAddress (frameBase s) 53 = frameBase s + 424#64 from rfl,
      doneS.output, doneT.output])
  have sameCount : n.bytes.size % RATE_256 = m.bytes.size % RATE_256 := by rw [same.count]
  rw [sameCount] at final finish
  unfold callCode
  rw [indexT, sameCount]
  change observations (initializationCode ++ fullBlocksCode code k ++
      finalBlockCode code (m.bytes.size % RATE_256) ++ returnCode) s =
    observations (initializationCode ++ fullBlocksCode code k ++
      finalBlockCode code (m.bytes.size % RATE_256) ++ returnCode) t
  simp only [observations_append, runRoundCode_append, init, loops, final, finish]


end Crypto.Keccak256.RISCV64
