import Proofs.ChaCha20.RISCV64LinkedGrants

namespace Crypto.ChaCha20.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Access)
open Crypto.ARM64.Imported (caller_read_of_bytes caller_write_of_bytes)

structure StreamGrants (s : CPU) (m : Arm64.Memory) : Prop where
  stackAlign : (s.reg 2#5).toNat % 16 = 0
  keyAlign : (streamKey s).toNat % 4 = 0
  nonceAlign : (streamNonce s).toNat % 4 = 0
  sourceAlign : 0 < remainingBytes s → (source s).toNat % 8 = 0
  targetAlign : 0 < remainingBytes s → (target s).toNat % 8 = 0
  keyRead : m.canRead (streamKey s) 32 = true
  nonceRead : m.canRead (streamNonce s) 12 = true
  frameRead : m.canRead (frameBase s) 96 = true
  frameWrite : m.canWrite (frameBase s) 96 = true
  scratchRead : ∀ i < 64, m.canRead (atByte (s.reg 2#5) i) 1 = true
  scratchWrite : ∀ i < 64, m.canWrite (atByte (s.reg 2#5) i) 1 = true
  counterRead : m.canRead (counterAddress s) 4 = true
  counterWrite : m.canWrite (counterAddress s) 4 = true
  sourceRead : ∀ i < remainingBytes s, m.canRead (atByte (source s) i) 1 = true
  targetWrite : ∀ i < remainingBytes s, m.canWrite (atByte (target s) i) 1 = true

private theorem at_block {s : CPU} {base : Addr} (pc : s.pc = atByte base (xorBodyOffset + 0x2c)) :
    (enterBlock s).pc = base := by
  rw [call_effect, callArguments]
  change s.pc - 1030#64 = base
  rw [pc]
  simp [atByte, xorBodyOffset, xorOffset, BitVec.sub_eq_add_neg, BitVec.add_assoc]

private theorem reserve_shape (s : CPU) : reserveBlock.step s = (s.advance 2).put 2#5 (frameBase s) := by
  simp only [reserveBlock, Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    frameBase, BitVec.sub_eq_add_neg]

set_option maxRecDepth 8192 in
private theorem prepared_registers (s : CPU) :
    let start := reserveBlock.step (enterBlock s)
    start.reg 2#5 = frameBase s ∧ key start = streamKey s ∧
    nonce start = streamNonce s ∧ destination start = s.reg 2#5 ∧
    start.reg counterReg = counterAddress s := by
  dsimp only
  rw [reserve_shape, call_effect]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (config := { decide := true }) [callArguments, frameBase, key, keyReg, nonce, nonceReg, counterReg,
      destination, outputReg, Crypto.HMACSHA256.RISCV64.setPC_reg, CPU.reg, CPU.put, CPU.advance, Crypto.HMACSHA256.RISCV64.setPC, Vector.getElem_set]

private theorem nested_data_grants {s : CPU} {base : Addr} {m : Arm64.Memory}
    (grant : StreamGrants s m) (aligned : base.toNat % 2 = 0) (exec : m.canExec base blockSize = true) :
    BlockGrants base ((reserveBlock.step (enterBlock s)).write m) := by
  obtain ⟨sp, key, nonce, target, counter⟩ := prepared_registers s
  refine ⟨aligned, exec, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (RISCV64.key (reserveBlock.step (enterBlock s))).toNat % 4 = 0
    rw [key]
    exact grant.keyAlign
  · change ((reserveBlock.step (enterBlock s)).reg counterReg).toNat % 4 = 0
    rw [counter, counterAddress, counterSlot, BitVec.toNat_add]
    change (((s.reg 2#5).toNat + 168) % 2^64) % 4 = 0
    have h := grant.stackAlign
    omega
  · change (RISCV64.nonce (reserveBlock.step (enterBlock s))).toNat % 4 = 0
    rw [nonce]
    exact grant.nonceAlign
  · change (destination (reserveBlock.step (enterBlock s))).toNat % 4 = 0
    rw [target]
    have h := grant.stackAlign
    omega
  · change ((reserveBlock.step (enterBlock s)).reg 2#5).toNat % 8 = 0
    rw [sp, frameBase, BitVec.toNat_sub]
    change ((2 ^ 64 - 96 + (s.reg 2#5).toNat) % 2 ^ 64) % 8 = 0
    have h := grant.stackAlign
    omega
  · change m.canRead (RISCV64.key (reserveBlock.step (enterBlock s))) 32 = true
    rw [key]
    exact grant.keyRead
  · change m.canRead ((reserveBlock.step (enterBlock s)).reg counterReg) 4 = true
    rw [counter]
    exact grant.counterRead
  · change m.canRead (RISCV64.nonce (reserveBlock.step (enterBlock s))) 12 = true
    rw [nonce]
    exact grant.nonceRead
  · change m.canWrite (destination (reserveBlock.step (enterBlock s))) 64 = true
    rw [target]
    exact caller_write_of_bytes m _ 64 grant.scratchWrite
  · change m.canRead ((reserveBlock.step (enterBlock s)).reg 2#5) 96 = true
    rw [sp]
    exact grant.frameRead
  · change m.canWrite ((reserveBlock.step (enterBlock s)).reg 2#5) 96 = true
    rw [sp]
    exact grant.frameWrite

private theorem execute_append (a b : List Op) (s : CPU) :
    execute (a ++ b) s = execute b (execute a s) := by
  simp only [execute, List.foldl_append]

private theorem copy_run (w : CopyWidth) (n : Nat) (s : CPU) :
    execute (copyPath w n) s = runCopy w n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [copyPath, execute_append (w.guard ++ w.copy), execute_append w.guard, ih]
    rfl

private theorem shifted_grants {s t : CPU} {m : Arm64.Memory} {n : Nat} (width : 8 * (n / 8) + n % 8 = n)
    (src : source t = atByte (source s) (8 * (n / 8)))
    (buf : scratch t = atByte (scratch s) (8 * (n / 8)))
    (dst : target t = atByte (target s) (8 * (n / 8)))
    (reads : ∀ i < n, m.canRead (atByte (source s) i) 1 = true)
    (stream : ∀ i < n, m.canRead (atByte (scratch s) i) 1 = true)
    (writes : ∀ i < n, m.canWrite (atByte (target s) i) 1 = true) :
    CopyGrants .byte (n % 8) t m := by
  refine ⟨by exact Nat.mod_one _, by exact Nat.mod_one _, by exact Nat.mod_one _, ?_, ?_, ?_⟩
  · intro i hi
    rw [src, atByte_add]
    exact reads _ (by change i < 1 * (n % 8) at hi; omega)
  · intro i hi
    rw [buf, atByte_add]
    exact stream _ (by change i < 1 * (n % 8) at hi; omega)
  · intro i hi
    rw [dst, atByte_add]
    exact writes _ (by change i < 1 * (n % 8) at hi; omega)

attribute [local irreducible] execute runCopy runIteration runBlock

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem iteration_data_granted {base : Addr} {s : CPU} {m : Arm64.Memory} (entry : IterationEntry s)
    (grant : StreamGrants s m) (positive : 0 < remainingBytes s) (pc : s.pc = atByte base (xorBodyOffset + 0x2c))
    (aligned : base.toNat % 2 = 0) (exec : m.canExec base blockSize = true) :
    ∀ a ∈ dataObservations (iterationPath s) s, a.permitted m = true := by
  let args := blockArguments ++ [localBlockCall]
  let b := enterBlock s
  let padded := nestedBlock s
  let prep := prepareCopy padded
  let n := chunkLength s
  let wordCode := copyPath .word (n / 8)
  let byteCode := copyPath .byte (n % 8)
  let mid := runCopy .word (n / 8) prep
  have stores : dataObservations args s = [.write (counterAddress s) .word] := by
    simp (config := {decide := true}) [args, dataObservations, blockArguments, localBlockCall,
      Op.accesses, xorScalar, xorMove, Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step, counterAddress,
      Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.reg_put]
  have loadArgs : execute args s = b := rfl
  have blockRun {base s : _} {acts out} (trace : AddressPath base s acts out) : execute acts s = out := by
    induction trace with
    | nil => simp only [execute, List.foldl_nil]
    | step _ _ _ _ ih => simpa only [execute, List.foldl_cons] using ih
  have blockDone : execute blockPath b = padded := blockRun (block_path b (at_block pc))
  have choice := choice_effect padded
  have output := nested_effect s entry.block
  have k (i : Fin 12) := output.saves i.val i.isLt
  have src := choice.source.trans (show source padded = source s from k 4)
  have dst := choice.target.trans (show target padded = target s from k 5)
  have buf := choice.stream.trans output.stack
  have count := congrArg BitVec.toNat (k 6)
  have amount : (leftInChunk prep).toNat = n := by
    rw [choice.chunk]
    change remainingBytes padded = remainingBytes s at count
    rw [count]
    rfl
  have nSmall : n ≤ 64 := Nat.min_le_left _ _
  have nFits : n ≤ remainingBytes s := Nat.min_le_right _ _
  have decomposition : 8 * (n / 8) + n % 8 = n := by omega
  have reads (i : Nat) (hi : i < n) : m.canRead (atByte (source prep) i) 1 = true := by
    rw [src]
    exact grant.sourceRead _ (hi.trans_le nFits)
  have stream (i : Nat) (hi : i < n) : m.canRead (atByte (scratch prep) i) 1 = true := by
    rw [buf]
    exact grant.scratchRead _ (hi.trans_le nSmall)
  have writes (i : Nat) (hi : i < n) : m.canWrite (atByte (target prep) i) 1 = true := by
    rw [dst]
    exact grant.targetWrite _ (hi.trans_le nFits)
  have words : CopyGrants .word (n / 8) prep m := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · change (source prep).toNat % 8 = 0
      rw [src]
      exact grant.sourceAlign positive
    · change (scratch prep).toNat % 8 = 0
      rw [buf]
      have sp := grant.stackAlign
      omega
    · change (target prep).toNat % 8 = 0
      rw [dst]
      exact grant.targetAlign positive
    · intro i hi
      exact reads i (by change i < 8 * (n / 8) at hi; omega)
    · intro i hi
      exact stream i (by change i < 8 * (n / 8) at hi; omega)
    · intro i hi
      exact writes i (by change i < 8 * (n / 8) at hi; omega)
  have result := copy_loop .word (n / 8) (n % 8) prep
    ⟨by rw [amount]; exact decomposition.symm, by change _ < 8; omega,
      fun i hi j hj => by
        rw [src, dst]
        exact entry.sourceSeparate _ (by change i < 8 * (n / 8) at hi; omega)
          _ (by change j < 8 * (n / 8) at hj; omega),
      fun i hi j hj => by
        rw [buf, dst]
        exact entry.streamSeparate _ (by change i < 8 * (n / 8) at hi; omega)
          _ (by change j < 8 * (n / 8) at hj; omega)⟩
  have bytes : CopyGrants .byte (n % 8) mid m :=
    shifted_grants decomposition result.nextSource result.nextScratch result.nextTarget reads stream writes
  have path : iterationPath s = args ++ (blockPath ++ (chunkChoice padded ++ (wordCode ++ byteCode))) := by
    simp only [iterationPath, args, padded, wordCode, byteCode, n, List.append_assoc]
  rw [path, data_observations_append args, stores, loadArgs,
    data_observations_append blockPath, blockDone, data_observations_append (chunkChoice padded),
    choice_has_no_data, choice_run, List.nil_append, data_observations_append wordCode]
  have move : execute wordCode prep = mid := copy_run ..
  change ∀ a ∈ [.write (counterAddress s) .word] ++ (dataObservations blockPath b ++ (dataObservations wordCode prep ++
    dataObservations byteCode (execute wordCode prep))), _
  rw [move]
  intro a found
  rcases List.mem_append.mp found with store | remaining
  · obtain rfl := List.mem_singleton.mp store
    change ((counterAddress s).toNat % 4 == 0 && m.canWrite (counterAddress s) 4) = true
    have align : (counterAddress s).toNat % 4 = 0 := by
      rw [counterAddress, counterSlot, BitVec.toNat_add]
      change (((s.reg 2#5).toNat + 168) % 2^64) % 4 = 0
      have h := grant.stackAlign
      omega
    simp [align, grant.counterWrite]
  rcases List.mem_append.mp remaining with block | later
  · exact block_data_granted (at_block pc) m (nested_data_grants grant aligned exec) a block
  · rcases List.mem_append.mp later with word | byte
    · exact copy_data_granted .word (n / 8) prep m words a word
    · exact copy_data_granted .byte (n % 8) mid m bytes a byte

private theorem after_chunk {s t : CPU} {m : Arm64.Memory} (start : StreamGrants s m)
    (done : IterationResult s t) : StreamGrants t m := by
  have block : frameBase t = frameBase s := congrArg (· - 96#64) done.stack
  have width (positive : 0 < remainingBytes t) : chunkLength s = 64 := by
    rw [done.remaining, chunkLength] at positive
    unfold chunkLength
    rw [Nat.min_eq_left (by omega)]
  have align (p : Addr) (before : p.toNat % 8 = 0) : (atByte p 64).toNat % 8 = 0 := by
    rw [atByte, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine ⟨by rw [done.stack]; exact start.stackAlign, by rw [done.key]; exact start.keyAlign,
    by rw [done.nonce]; exact start.nonceAlign,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    rw [done.nextSource, width h]
    exact align _ (start.sourceAlign (by have := done.remaining; omega))
  · intro h
    rw [done.nextTarget, width h]
    exact align _ (start.targetAlign (by have := done.remaining; omega))
  · simpa only [done.key] using start.keyRead
  · simpa only [done.nonce] using start.nonceRead
  · simpa only [block] using start.frameRead
  · simpa only [block] using start.frameWrite
  · intro i hi
    rw [done.stack]
    exact start.scratchRead i hi
  · intro i hi
    rw [done.stack]
    exact start.scratchWrite i hi
  · simpa only [counterAddress, done.stack] using start.counterRead
  · simpa only [counterAddress, done.stack] using start.counterWrite
  · intro i hi
    rw [done.nextSource, atByte_add]
    have := done.remaining
    exact start.sourceRead _ (by omega)
  · intro i hi
    rw [done.nextTarget, atByte_add]
    have := done.remaining
    exact start.targetWrite _ (by omega)

private theorem stream_entry_pc (s : CPU) (p : Addr) (entry : StreamEntry s) (even : p.toNat % 2 = 0) :
    StreamEntry (Crypto.HMACSHA256.RISCV64.setPC s p) :=
  ⟨⟨even, entry.nested.keyScratch, entry.nested.nonceScratch, entry.nested.keyFrame, entry.nested.nonceFrame, entry.nested.keyCounter, entry.nested.nonceCounter⟩,
    entry.sourceStable, entry.targetStable, entry.sourceTarget, entry.keyTarget, entry.nonceTarget⟩

private theorem stream_grants_pc {s : CPU} {m : Arm64.Memory} (entry : StreamGrants s m) (p : Addr) :
    StreamGrants (Crypto.HMACSHA256.RISCV64.setPC s p) m :=
  ⟨entry.stackAlign, entry.keyAlign, entry.nonceAlign, entry.sourceAlign, entry.targetAlign,
    entry.keyRead, entry.nonceRead, entry.frameRead, entry.frameWrite, entry.scratchRead,
    entry.scratchWrite, entry.counterRead, entry.counterWrite, entry.sourceRead, entry.targetWrite⟩

private theorem at_aligned {base : Addr} {pos : Nat} (aligned : base.toNat % 2 = 0) (even : pos % 2 = 0) :
    (atByte base pos).toNat % 2 = 0 := by
  rw [atByte, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8500000 in
theorem chunks_data_granted {base : Addr} (n : Nat) (s : CPU) (m : Arm64.Memory)
    (entry : StreamEntry s) (grant : StreamGrants s m) (count : n = (remainingBytes s + 63) / 64)
    (pc : s.pc = atByte base (xorBodyOffset + 0x28)) (aligned : base.toNat % 2 = 0)
    (exec : m.canExec base blockSize = true) :
    ∀ a ∈ dataObservations (chunksPath n s) s, a.permitted m = true := by
  induction n generalizing s with
  | zero =>
    have empty : dataObservations (chunksPath 0 s) s = [] := rfl
    simp only [empty, List.not_mem_nil, false_implies, implies_true]
  | succ n ih =>
    let started := execute [inputGuard] s
    let done := runIteration started
    have live : 0 < remainingBytes s := by omega
    have shape : started = Crypto.HMACSHA256.RISCV64.setPC s (s.pc + 4#64) := by
      change execute [inputGuard] s = _
      rw [input_guard, if_neg]
      intro zero
      simp [remainingBytes, zero] at live
    have sameCount : remainingBytes started = remainingBytes s := by rw [shape]; rfl
    have inBody : started.pc = atByte base (xorBodyOffset + 0x2c) := by
      rw [shape]
      change s.pc + 4#64 = _
      rw [pc]
      simp [atByte, xorBodyOffset, xorOffset, BitVec.add_assoc]
    have bodyEntry : StreamEntry started := by
      have evenAt : started.pc.toNat % 2 = 0 := by rw [inBody]; exact at_aligned aligned (by decide)
      rw [shape] at evenAt ⊢
      exact stream_entry_pc s _ entry evenAt
    have bodyGrant : StreamGrants started m := by
      rw [shape]
      exact stream_grants_pc grant _
    have iter := copy_entry bodyEntry
    have covered := iteration_data_granted iter bodyGrant (sameCount.symm ▸ live) inBody aligned exec
    have outcome := iteration_effect started iter
    have nextPC : done.pc = atByte base (xorBodyOffset + 0x28) := by
      rw [outcome.pc, inBody]
      simp [atByte, xorBodyOffset, xorOffset, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    have nextAligned : done.pc.toNat % 2 = 0 := by rw [nextPC]; exact at_aligned aligned (by decide)
    have tailEntry := advance bodyEntry outcome nextAligned
    have tailGrant := after_chunk bodyGrant outcome
    have rest : n = (remainingBytes done + 63) / 64 := by
      rw [outcome.remaining, chunkLength, sameCount]
      by_cases small : remainingBytes s ≤ 64
      · rw [Nat.min_eq_right small]
        omega
      · rw [Nat.min_eq_left (by omega)]
        omega
    have empty : dataObservations [inputGuard] s = [] := rfl
    rw [chunksPath, List.append_assoc, data_observations_append [inputGuard], empty, List.nil_append,
      data_observations_append (iterationPath started)]
    have execute_iteration : execute (iterationPath started) started = done := by
      have executed {base s t code} (path : LinkedPath base s code t) : execute code s = t := by
        induction path with
        | nil => simp only [execute, List.foldl_nil]
        | step _ _ _ _ ih => simpa only [execute, List.foldl_cons] using ih
      exact executed (iteration_path iter inBody)
    rw [execute_iteration]
    intro a seen
    rcases List.mem_append.mp seen with here | later
    · exact covered a here
    · exact ih done tailEntry tailGrant rest nextPC a later

end Crypto.ChaCha20.RISCV64
