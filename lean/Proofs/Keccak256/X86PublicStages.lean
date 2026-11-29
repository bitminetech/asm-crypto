import Proofs.Keccak256.X86Public

namespace Crypto.Keccak256.X86_64

open X86
open EthLib.Cryptography.Hash.Keccak
open Crypto.HMACSHA256.X86_64 (localAccesses storeSteps storeWord copySteps copyByte copySteps_prefix copy_done)

private theorem run_append (a b : List Instr) (cpu : Cpu) :
    runRoundCode (a ++ b) cpu = runRoundCode b (runRoundCode a cpu) := by
  simp only [runRoundCode, List.foldl_append]

theorem linear_end_pc (code : List Instr) (s : Cpu) (linear : code.all (fun i => sequential i.op) = true)
    (complete : (runRoundCode code s).ms = none) :
    (runRoundCode code s).rip = s.rip + BitVec.ofNat 64 (code.map Instr.len).sum := by
  induction code generalizing s with
  | nil => simp [runRoundCode]
  | cons i rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at linear
    change (runRoundCode rest (X86.step i s)).rip = _
    have live := run_live_before rest (X86.step i s) complete
    rw [ih _ linear.2 complete, sequential_pc i s linear.1 live, List.map_cons, List.sum_cons,
      BitVec.ofNat_add, BitVec.add_assoc]

theorem zeros_public (s t : Cpu) (total n : Nat) (limit : n ≤ total + 1) (fits : total < 2^64)
    (leftLive : s.ms = none) (rightLive : t.ms = none) (leftDf : s.flags.df = false) (rightDf : t.flags.df = false)
    (leftCount : s.regs.get .rcx = BitVec.ofNat 64 total) (rightCount : t.regs.get .rcx = BitVec.ofNat 64 total)
    (leftZero : s.regs.get .rax = 0#64) (rightZero : t.regs.get .rax = 0#64)
    (pc : s.rip = t.rip) (dest : s.regs.get .rdi = t.regs.get .rdi) :
    observations (List.replicate n storeWord) s = observations (List.replicate n storeWord) t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have a := zero_prefix s total n (by omega) fits leftLive leftDf leftCount leftZero
    have b := zero_prefix t total n (by omega) fits rightLive rightDf rightCount rightZero
    have samePC := a.rip.trans (pc.trans b.rip.symm)
    have sameDest : (storeSteps s n).regs.get .rdi = (storeSteps t n).regs.get .rdi := by rw [a.dest, b.dest, dest]
    have sameCount := a.count.trans b.count.symm
    have last : observations [storeWord] (storeSteps s n) = observations [storeWord] (storeSteps t n) := by
      simp only [observations, localAccesses, storeWord, Option.getD_some, samePC, sameDest, sameCount]
    rw [List.replicate_add, observations_append, observations_append, run_stores, run_stores, ih (by omega), List.replicate_one, last]

theorem copies_public (s t : Cpu) (total n : Nat) (limit : n ≤ total + 1) (fits : total < 2^64)
    (leftLive : s.ms = none) (rightLive : t.ms = none) (leftDf : s.flags.df = false) (rightDf : t.flags.df = false)
    (leftCount : s.regs.get .rcx = BitVec.ofNat 64 total) (rightCount : t.regs.get .rcx = BitVec.ofNat 64 total)
    (leftApart : ∀ i < total, total ≤ (s.regs.get .rsi + BitVec.ofNat 64 i - s.regs.get .rdi).toNat)
    (rightApart : ∀ i < total, total ≤ (t.regs.get .rsi + BitVec.ofNat 64 i - t.regs.get .rdi).toNat)
    (pc : s.rip = t.rip) (dest : s.regs.get .rdi = t.regs.get .rdi) (source : s.regs.get .rsi = t.regs.get .rsi) :
    observations (List.replicate n copyByte) s = observations (List.replicate n copyByte) t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have a := copySteps_prefix s total n leftLive leftDf leftCount fits leftApart (by omega)
    have b := copySteps_prefix t total n rightLive rightDf rightCount fits rightApart (by omega)
    have samePC := a.rip.trans (pc.trans b.rip.symm)
    have sameSource : (copySteps s n).regs.get .rsi = (copySteps t n).regs.get .rsi := by rw [a.source, b.source, source]
    have sameDest : (copySteps s n).regs.get .rdi = (copySteps t n).regs.get .rdi := by rw [a.dest, b.dest, dest]
    have sameCount := a.remaining.trans b.remaining.symm
    have last : observations [copyByte] (copySteps s n) = observations [copyByte] (copySteps t n) := by
      simp only [observations, localAccesses, copyByte, Option.getD_some,
        samePC, sameDest, sameSource, sameCount]
    rw [List.replicate_add, observations_append, observations_append, run_copies, run_copies, ih (by omega), List.replicate_one, last]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem tail_public {base : Val} (s t : Cpu) (m n : ByteArray) (same : m.size = n.size)
    (left : TailEntry base s m) (right : TailEntry base t n)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (source : s.regs.get .rsi = t.regs.get .rsi) :
    observations (tailCode (m.size % RATE_256)) s = observations (tailCode (m.size % RATE_256)) t := by
  let rem := m.size % RATE_256
  have remainder : n.size % RATE_256 = rem := by simp [rem, same]
  have short : rem < 136 := Nat.mod_lt _ (by decide)
  obtain ⟨sExit, _, l⟩ := prepare_tail s m left
  obtain ⟨tExit, _, rRaw⟩ := prepare_tail t n right
  have r : TailStages t rem := remainder ▸ rRaw
  have zPC : (tailInitial s).rip = (tailInitial t).rip := by
    unfold tailInitial
    rw [linear_end_pc _ _ (by decide +kernel) l.zeroLive, linear_end_pc _ _ (by decide +kernel) r.zeroLive,
      left.pc, right.pc]
  have head := linear_observations tailZeroSetup s t (by decide +kernel) (left.pc.trans right.pc.symm)
    l.zeroLive r.zeroLive rfl
  have zDest := l.zeroDest.trans ((congrArg (· + 200#64) stack).trans r.zeroDest.symm)
  have clear := zeros_public (tailInitial s) (tailInitial t) 17 18 (by decide) (by decide)
    l.zeroLive r.zeroLive l.zeroDf r.zeroDf l.zeroCount r.zeroCount l.zeroValue r.zeroValue zPC zDest
  have sClear := zero_done (tailInitial s) 17 (by decide) l.zeroLive l.zeroDf l.zeroCount l.zeroValue
  have tClear := zero_done (tailInitial t) 17 (by decide) r.zeroLive r.zeroDf r.zeroCount r.zeroValue
  have clearPC : (tailCleared s).rip = (tailCleared t).rip :=
    sClear.1.trans ((congrArg (· + 3#64) zPC).trans tClear.1.symm)
  have setup := linear_observations tailCopySetup (tailCleared s) (tailCleared t) (by decide +kernel)
    clearPC l.copyLive r.copyLive (by
      rw [copy_setup_data _ l.clearedLive, copy_setup_data _ r.clearedLive, l.clearedStack, r.clearedStack, stack])
  have copyPC : (tailCopyStart s).rip = (tailCopyStart t).rip := by
    unfold tailCopyStart
    rw [linear_end_pc _ _ (by decide +kernel) l.copyLive, linear_end_pc _ _ (by decide +kernel) r.copyLive, clearPC]
  have sa : ∀ i < rem, rem ≤ ((tailCopyStart s).regs.get .rsi + BitVec.ofNat 64 i - (tailCopyStart s).regs.get .rdi).toNat := by
    rw [l.copyFrom, l.copyDest]
    exact fun i fit => Nat.le_trans (by omega) (left.separated i fit)
  have ta : ∀ i < rem, rem ≤ ((tailCopyStart t).regs.get .rsi + BitVec.ofNat 64 i - (tailCopyStart t).regs.get .rdi).toNat := by
    rw [r.copyFrom, r.copyDest]
    exact fun i fit => Nat.le_trans (by omega) (right.separated i (remainder.symm ▸ fit))
  have copy := copies_public (tailCopyStart s) (tailCopyStart t) rem (rem + 1) (Nat.le_refl _) (by omega)
    l.copyLive r.copyLive l.copyDf r.copyDf l.copyCount r.copyCount sa ta copyPC
    (l.copyDest.trans ((congrArg (· + 200#64) stack).trans r.copyDest.symm))
    (l.copyFrom.trans (source.trans r.copyFrom.symm))
  have sCopied := copy_done (tailCopyStart s) rem l.copyLive l.copyDf l.copyCount (by omega) sa
  have tCopied := copy_done (tailCopyStart t) rem r.copyLive r.copyDf r.copyCount (by omega) ta
  have copiedPC : (tailCopied s rem).rip = (tailCopied t rem).rip :=
    sCopied.1.trans ((congrArg (· + 2#64) copyPC).trans tCopied.1.symm)
  have eq (cpu : Cpu) :
      runRoundCode (tailCode rem) cpu = runRoundCode suffixCode (tailCopied cpu rem) := by
    simp only [tailCode, run_append, run_stores, run_copies, tailInitial, tailCleared, tailCopyStart, tailCopied]
  have sl : (runRoundCode suffixCode (tailCopied s rem)).ms = none := by
    rw [← eq]
    exact sExit.live
  have tl : (runRoundCode suffixCode (tailCopied t rem)).ms = none := by
    rw [← eq, ← remainder]
    exact tExit.live
  have pad := linear_observations suffixCode (tailCopied s rem) (tailCopied t rem) (by decide +kernel)
    copiedPC sl tl (by rw [suffix_data _ rem l.copiedLive l.copiedCount, suffix_data _ rem r.copiedLive r.copiedCount,
      l.copiedStack, r.copiedStack, stack])
  change observations (tailCode rem) s = observations (tailCode rem) t
  simp only [tailCode, observations_append, run_append, run_stores, run_copies]
  change (((observations tailZeroSetup s ++ observations (List.replicate 18 storeWord) (tailInitial s)) ++
    observations tailCopySetup (tailCleared s)) ++ observations (List.replicate (rem + 1) copyByte) (tailCopyStart s)) ++
    observations suffixCode (tailCopied s rem) = _
  change _ = (((observations tailZeroSetup t ++ observations (List.replicate 18 storeWord) (tailInitial t)) ++
    observations tailCopySetup (tailCleared t)) ++ observations (List.replicate (rem + 1) copyByte) (tailCopyStart t)) ++
    observations suffixCode (tailCopied t rem)
  rw [head, clear, setup, copy, pad]

theorem guard_public {base frame input digest : Val} (s t : Cpu) (m n : ByteArray) (index : Nat)
    (left : FullBlockEntry base frame input digest m s index) (right : FullBlockEntry base frame input digest n t index)
    (sLive : (runRoundCode blockGuard s).ms = none) (tLive : (runRoundCode blockGuard t).ms = none) :
    observations blockGuard s = observations blockGuard t :=
  linear_observations blockGuard s t (by decide +kernel) (left.pc.trans right.pc.symm) sLive tLive (by
    rw [guard_data _ left.live, guard_data _ right.live, left.stack, right.stack])

set_option maxRecDepth 8192 in
theorem full_blocks_public {base frame input digest : Val} {code : List Instr} (identified : roundCode = some code)
    (s t : Cpu) (m n : ByteArray) (same : m.size = n.size) (mFits : m.size < 2^64) (nFits : n.size < 2^64)
    (count : Nat) (bound : count ≤ m.size / RATE_256)
    (left : FullBlockEntry base frame input digest m s 0) (right : FullBlockEntry base frame input digest n t 0) :
    observations (fullBlocksCode code count) s = observations (fullBlocksCode code count) t := by
  induction count with
  | zero => rfl
  | succ count ih =>
    let a := runRoundCode (fullBlocksCode code count) s
    let b := runRoundCode (fullBlocksCode code count) t
    have enough : RATE_256 * (count + 1) ≤ m.size := by
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le (by decide : 0 < RATE_256)).mp bound
    obtain ⟨l, _, _⟩ := run_full_blocks identified s m mFits left count (by omega)
    have earlier : count ≤ n.size / RATE_256 := by rw [← same]; omega
    obtain ⟨r, _, _⟩ := run_full_blocks identified t n nFits right count earlier
    obtain ⟨_, _, _, ls⟩ := run_full_block identified a m mFits count enough l
    obtain ⟨_, _, _, rs⟩ := run_full_block identified b n nFits count (same ▸ enough) r
    have guard := guard_public a b m n count l r ls.entry.live rs.entry.live
    have block := block_public identified _ _ _ _ ls.entry rs.entry (ls.stack.trans rs.stack.symm)
      (ls.source.trans rs.source.symm)
    have last : observations (fullBlockCode code) a = observations (fullBlockCode code) b := by
      simp only [fullBlockCode, observations_append, guard, block]
    rw [fullBlocksCode, observations_append, observations_append, ih (by omega), last]

theorem final_public {base frame input digest : Val} {code : List Instr} (identified : roundCode = some code)
    (s t : Cpu) (m n : ByteArray) (same : m.size = n.size)
    (left : FullBlockEntry base frame input digest m s (m.size / RATE_256))
    (right : FullBlockEntry base frame input digest n t (n.size / RATE_256)) :
    observations (finalBlockCode code (m.size % RATE_256)) s =
      observations (finalBlockCode code (n.size % RATE_256)) t := by
  obtain ⟨_, _, _, _, _, _, _, _, l⟩ := run_final identified s m left
  obtain ⟨_, _, _, _, _, _, _, _, r⟩ := run_final identified t n right
  have rIndex : FullBlockEntry base frame input digest n t (m.size / RATE_256) := by rw [same]; exact right
  have guard := guard_public s t m n _ left rIndex l.tail.live r.tail.live
  have tail := tail_public _ _ m n same l.tail r.tail (l.tailStack.trans r.tailStack.symm) (by
    rw [l.tailSource, r.tailSource, same])
  have last := block_public identified _ _ _ _ l.block r.block (l.blockStack.trans r.blockStack.symm)
    (l.blockSource.trans r.blockSource.symm)
  have equalSize : m.size % RATE_256 = n.size % RATE_256 := congrArg (· % RATE_256) same
  rw [← equalSize] at last ⊢
  have prepared (cpu : Cpu) :
      runRoundCode (tailCode (m.size % RATE_256)) (runRoundCode blockGuard cpu) =
        finalPrepared cpu (m.size % RATE_256) := rfl
  simp only [finalBlockCode, observations_append, run_append, prepared, guard, tail, last]

end Crypto.Keccak256.X86_64
