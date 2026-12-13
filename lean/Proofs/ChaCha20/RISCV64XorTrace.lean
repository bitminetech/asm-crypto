import Proofs.ChaCha20.RISCV64LinkedScheduling

namespace Crypto.ChaCha20.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.HMACSHA256.RISCV64 (setPC setPC_reg)

private def linearPrefix : List Op → Bool
  | [] => true
  | op :: tail => (tail.isEmpty || op.linear) && linearPrefix tail

private theorem linear_pc (op : Op) (known : op.linear = true) (s : CPU) :
    (op.step s).pc = atByte s.pc op.width := by
  cases op with
  | addImmediateWord => rfl
  | core op =>
    cases op with
    | sub | lui => rfl
    | jal => contradiction
    | scalar instr => exact instr.linear_pc known s

private theorem fixed_arity (op : Op) (s t : CPU) :
    ((op.accesses s).drop 1).length = ((op.accesses t).drop 1).length := by
  cases op with
  | addImmediateWord => rfl
  | core i =>
    cases i with
    | sub | lui | jal => rfl
    | scalar i =>
      rcases i with ⟨i, width⟩
      cases i <;> rfl

private theorem access_head (op : Op) (s : CPU) :
    op.accesses s = .fetch s.pc op.width :: (op.accesses s).drop 1 := by
  cases op with
  | addImmediateWord => rfl
  | core op => cases op <;> rfl

theorem linear_observations (code : List Op) (s t : CPU) (linear : linearPrefix code = true)
    (pc : s.pc = t.pc) (same : dataObservations code s = dataObservations code t) :
    observations code s = observations code t := by
  induction code generalizing s t with
  | nil => rfl
  | cons i tail ih =>
    change (i.accesses s).drop 1 ++ dataObservations tail (i.step s) =
      (i.accesses t).drop 1 ++ dataObservations tail (i.step t) at same
    obtain ⟨data, remaining⟩ := List.append_inj same (fixed_arity i s t)
    have head : i.accesses s = i.accesses t :=
      (access_head i s).trans ((congrArg₂ List.cons (congrArg (fun pc => Access.fetch pc i.width) pc) data).trans
        (access_head i t).symm)
    cases tail with
    | nil => exact congrArg (fun a => [a]) head
    | cons next tail =>
      have step := Bool.and_eq_true_iff.mp linear
      have straight : i.linear = true := step.1
      have after : (i.step s).pc = (i.step t).pc := by rw [linear_pc i straight s, linear_pc i straight t, pc]
      exact congrArg₂ List.cons head (ih _ _ step.2 after remaining)

private theorem execute_append (a b : List Op) (s : CPU) :
    execute (a ++ b) s = execute b (execute a s) := by simp only [execute, List.foldl_append]

structure SameCopyState (s t : CPU) : Prop where
  pc : s.pc = t.pc
  source : source s = source t
  target : target s = target t
  scratch : scratch s = scratch t
  left : leftInChunk s = leftInChunk t

private theorem guard_public (w : CopyWidth) {s t : CPU} (agree : SameCopyState s t) :
    SameCopyState (execute w.guard s) (execute w.guard t) := by
  have a := copy_guard w s
  have b := copy_guard w t
  refine ⟨?_, a.2.1.trans (agree.source.trans b.2.1.symm),
    a.2.2.1.trans (agree.target.trans b.2.2.1.symm), a.2.2.2.1.trans (agree.scratch.trans b.2.2.2.1.symm),
    a.2.2.2.2.1.trans (agree.left.trans b.2.2.2.2.1.symm)⟩
  rw [a.2.2.2.2.2.1, b.2.2.2.2.2.1, agree.pc, agree.left]

private theorem copy_public (w : CopyWidth) {s t : CPU} (agree : SameCopyState s t) :
    SameCopyState (execute w.copy s) (execute w.copy t) := by
  have a := copy_step w s
  have b := copy_step w t
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [a.2.2.2.2.2.1, b.2.2.2.2.2.1, agree.pc]
  · rw [a.2.1, b.2.1, agree.source]
  · rw [a.2.2.1, b.2.2.1, agree.target]
  · rw [a.2.2.2.1, b.2.2.2.1, agree.scratch]
  · rw [a.2.2.2.2.1, b.2.2.2.2.1, agree.left]

private theorem copy_loop_public (w : CopyWidth) (n : Nat) (s t : CPU) (same : SameCopyState s t) :
    observations (copyPath w n) s = observations (copyPath w n) t ∧
      SameCopyState (runCopy w n s) (runCopy w n t) := by
  have guard : linearPrefix w.guard = true := by cases w <;> decide +kernel
  have step : linearPrefix w.copy = true := by cases w <;> decide +kernel
  induction n generalizing s t with
  | zero =>
    refine ⟨linear_observations w.guard s t guard same.pc ?_, guard_public w same⟩
    rw [copy_guard_accesses, copy_guard_accesses]
  | succ n ih =>
    let x := execute w.guard s
    let y := execute w.guard t
    have h₁ := linear_observations w.guard s t guard same.pc (by rw [copy_guard_accesses, copy_guard_accesses])
    have g : SameCopyState x y := guard_public w same
    have h₂ := linear_observations w.copy x y step g.pc (by rw [copy_accesses, copy_accesses, g.source, g.scratch, g.target])
    have ⟨h₃, endAgree⟩ := ih _ _ (copy_public w g)
    refine ⟨?_, endAgree⟩
    rw [copyPath, List.append_assoc, observations_append w.guard _ s, observations_append w.guard _ t, h₁,
      observations_append w.copy _ x, observations_append w.copy _ y, h₂, h₃]

structure SameStreamState (s t : CPU) : Prop where
  pc : s.pc = t.pc
  stack : s.reg 2#5 = t.reg 2#5
  key : streamKey s = streamKey t
  nonce : streamNonce s = streamNonce t
  source : source s = source t
  target : target s = target t
  count : remainingBytes s = remainingBytes t

private theorem call_values (s : CPU) :
    let out := enterBlock s
    out.pc = s.pc - 1030#64 ∧ out.reg 1#5 = s.pc + 14#64 ∧ out.reg 2#5 = s.reg 2#5 ∧
      key out = streamKey s ∧ nonce out = streamNonce s ∧ destination out = s.reg 2#5 ∧
      out.reg counterReg = counterAddress s := by
  simp (config := { decide := true }) [call_effect, callArguments, key, nonce, destination, keyReg, nonceReg, counterReg,
    outputReg, setPC_reg, CPU.reg, CPU.put,
    Crypto.HMACSHA256.RISCV64.setPC, Vector.getElem_set]

private theorem SameStreamState.call {s t : CPU} (agree : SameStreamState s t) :
    SameBlockAddresses (enterBlock s) (enterBlock t) := by
  obtain ⟨a, link, sp, k, n, out, ctr⟩ := call_values s
  obtain ⟨b, link', sp', k', n', out', ctr'⟩ := call_values t
  exact ⟨a.trans ((congrArg (· - 1030#64) agree.pc).trans b.symm),
    link.trans ((congrArg (· + 14#64) agree.pc).trans link'.symm), sp.trans (agree.stack.trans sp'.symm),
    k.trans (agree.key.trans k'.symm),
    ctr.trans ((congrArg (· + counterSlot) agree.stack).trans ctr'.symm), n.trans (agree.nonce.trans n'.symm), out.trans (agree.stack.trans out'.symm)⟩

private theorem SameStreamState.block {s t : CPU} (agree : SameStreamState s t) (a : NestedEntry s) (b : NestedEntry t) :
    SameStreamState (nestedBlock s) (nestedBlock t) := by
  have x := nested_effect s a
  have y := nested_effect t b
  refine ⟨x.pc.trans ((congrArg (· + 14#64) agree.pc).trans y.pc.symm),
    x.stack.trans (agree.stack.trans y.stack.symm), ?_, ?_, ?_, ?_, ?_⟩
  · exact (x.saves 1 (by decide)).trans (agree.key.trans (y.saves 1 (by decide)).symm)
  · exact (x.saves 2 (by decide)).trans (agree.nonce.trans (y.saves 2 (by decide)).symm)
  · exact (x.saves 4 (by decide)).trans (agree.source.trans (y.saves 4 (by decide)).symm)
  · exact (x.saves 5 (by decide)).trans (agree.target.trans (y.saves 5 (by decide)).symm)
  · exact (congrArg BitVec.toNat (x.saves 6 (by decide))).trans
      (agree.count.trans (congrArg BitVec.toNat (y.saves 6 (by decide))).symm)

set_option maxRecDepth 8192 in
private theorem choose_public {s t : CPU} (same : SameStreamState s t) :
    chunkChoice s = chunkChoice t ∧ observations (chunkChoice s) s = observations (chunkChoice t) t ∧
      SameCopyState (prepareCopy s) (prepareCopy t) := by
  have shape : chunkChoice s = chunkChoice t := by unfold chunkChoice; rw [same.count]
  have x := choice_effect s
  have y := choice_effect t
  have choosePC : (execute decisionPrefix s).pc = (execute decisionPrefix t).pc := by
    rw [decision_pc, decision_pc, same.pc, same.count]
  have shapeTail : choiceTail (decide (remainingBytes s < 64)) = choiceTail (decide (remainingBytes t < 64)) := by
    rw [same.count]
  have noData (b : Bool) (s : CPU) : dataObservations (choiceTail b) s = [] := by cases b <;> rfl
  have preNoData (s : CPU) : dataObservations decisionPrefix s = [] := rfl
  have preLinear : linearPrefix decisionPrefix = true := by decide +kernel
  have h₁ := linear_observations decisionPrefix s t preLinear same.pc (by rw [preNoData, preNoData])
  have h₂ := linear_observations (choiceTail (decide (remainingBytes s < 64))) (execute decisionPrefix s)
    (execute decisionPrefix t) (by cases decide (remainingBytes s < 64) <;> decide +kernel) choosePC
    (by rw [noData, noData])
  refine ⟨shape, ?_, ?_⟩
  · unfold chunkChoice
    rw [← shapeTail, observations_append decisionPrefix _ s, observations_append decisionPrefix _ t, h₁, h₂]
  · refine ⟨?_, x.source.trans (same.source.trans y.source.symm), x.target.trans (same.target.trans y.target.symm),
      x.stream.trans (same.stack.trans y.stream.symm), ?_⟩
    · rw [x.pc, y.pc, same.pc]
    · apply BitVec.eq_of_toNat_eq
      rw [x.chunk, y.chunk, same.count]

private theorem copy_executed (w : CopyWidth) (n : Nat) (s : CPU) : execute (copyPath w n) s = runCopy w n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [copyPath, execute_append (w.guard ++ w.copy), execute_append w.guard, ih, runCopy]

private theorem executed_block {base : Addr} {s t : CPU} {ops : List Op}
    (path : AddressPath base s ops t) : execute ops s = t := by
  induction path with
  | nil => rfl
  | step _ _ _ _ ih => exact ih

attribute [local irreducible] execute runCopy runBlock runChunks

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7500000 in
theorem iteration_public {s t : CPU} (same : SameStreamState s t) (a : NestedEntry s) (b : NestedEntry t) :
    observations (iterationPath s) s = observations (iterationPath t) t := by
  let args := blockArguments ++ [localBlockCall]
  have stores (s : CPU) : dataObservations args s = [.write (counterAddress s) .word] := by
    simp (config := {decide := true}) [args, dataObservations, blockArguments, localBlockCall,
      Op.accesses, xorScalar, xorMove, Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step, counterAddress,
      Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.reg_put]
  have straight : linearPrefix (blockArguments ++ [localBlockCall]) = true := by decide +kernel
  have header := linear_observations args s t straight same.pc (by rw [stores, stores, counterAddress, counterAddress, same.stack])
  have block := block_public_trace same.call
  have argsRun (s : CPU) : execute args s = enterBlock s := rfl
  have blockRun (s : CPU) : execute blockPath (enterBlock s) = nestedBlock s := executed_block (block_path _ rfl)
  have ⟨path, choice, atCopy⟩ := choose_public (same.block a b)
  have length : chunkLength s = chunkLength t := congrArg (min 64) same.count
  have words := copy_loop_public .word (chunkLength s / 8) _ _ atCopy
  have bytes := copy_loop_public .byte (chunkLength s % 8) _ _ words.2
  have pieces (x : CPU) : iterationPath x = args ++ (blockPath ++ (chunkChoice (nestedBlock x) ++
      (copyPath .word (chunkLength x / 8) ++ copyPath .byte (chunkLength x % 8)))) := by
    simp only [iterationPath, args, List.append_assoc]
  rw [pieces s, pieces t, ← length, observations_append args _ s, observations_append args _ t, header,
    argsRun s, argsRun t, observations_append blockPath, observations_append blockPath, block,
    blockRun s, blockRun t]
  rw [observations_append (chunkChoice (nestedBlock s)), observations_append (chunkChoice (nestedBlock t)),
    choice, choice_run, choice_run, observations_append (copyPath .word _), observations_append (copyPath .word _),
    words.1, copy_executed, copy_executed, bytes.1]

private theorem SameStreamState.after_guard {s t : CPU} (h : SameStreamState s t) :
    SameStreamState (execute [inputGuard] s) (execute [inputGuard] t) := by
  rw [input_guard, input_guard]
  have count : s.reg 22#5 = t.reg 22#5 := BitVec.eq_of_toNat_eq h.count
  refine ⟨?_, h.stack, h.key, h.nonce, h.source, h.target, h.count⟩
  change s.pc + (if s.reg 22#5 = 0 then 100#64 else 4#64) = t.pc + _
  rw [h.pc, count]

private theorem SameStreamState.advance {s t x y : CPU} (h : SameStreamState s t)
    (a : IterationResult s x) (b : IterationResult t y) : SameStreamState x y := by
  have count : chunkLength s = chunkLength t := congrArg (min 64) h.count
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [a.pc, b.pc, h.pc]
  · rw [a.stack, b.stack, h.stack]
  · rw [a.key, b.key, h.key]
  · rw [a.nonce, b.nonce, h.nonce]
  · rw [a.nextSource, b.nextSource, h.source, count]
  · rw [a.nextTarget, b.nextTarget, h.target, count]
  · rw [a.remaining, b.remaining, h.count, count]

private theorem guard_entry (s : CPU) (entry : StreamEntry s) : StreamEntry (execute [inputGuard] s) := by
  rw [input_guard]
  have even := entry.nested.aligned
  have align : (s.pc + if s.reg 22#5 = 0 then 100#64 else 4#64).toNat % 2 = 0 := by
    split
    · rw [BitVec.toNat_add]
      change ((s.pc.toNat + 100) % 2 ^ 64) % 2 = 0
      omega
    · rw [BitVec.toNat_add]
      change ((s.pc.toNat + 4) % 2 ^ 64) % 2 = 0
      omega
  exact ⟨⟨align, entry.nested.keyScratch, entry.nested.nonceScratch, entry.nested.keyFrame,
    entry.nested.nonceFrame, entry.nested.keyCounter, entry.nested.nonceCounter⟩, entry.sourceStable, entry.targetStable, entry.sourceTarget, entry.keyTarget, entry.nonceTarget⟩

private theorem iteration_even (s : CPU) (entry : IterationEntry s) : (runIteration s).pc.toNat % 2 = 0 := by
  rw [(iteration_effect s entry).pc, BitVec.toNat_sub]
  have even := entry.block.aligned
  change ((2 ^ 64 - 4 + s.pc.toNat) % 2 ^ 64) % 2 = 0
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6900000 in
private theorem chunks_public (n : Nat) (s t : CPU)
    (entryA : StreamEntry s) (entryB : StreamEntry t) (same : SameStreamState s t)
    (count : n = (remainingBytes s + 63) / 64)
    {base : Addr} (pc : s.pc = atByte base (xorBodyOffset + 0x28)) :
    observations (chunksPath n s) s = observations (chunksPath n t) t := by
  have head (s t : CPU) (same : s.pc = t.pc) : observations [inputGuard] s = observations [inputGuard] t :=
    linear_observations [inputGuard] s t (by decide +kernel) same rfl
  induction n generalizing s t with
  | zero => exact head s t same.pc
  | succ n ih =>
    have header := head s t same.pc
    let x := execute [inputGuard] s
    let y := execute [inputGuard] t
    let u := runIteration x
    let v := runIteration y
    have atStart : SameStreamState x y := same.after_guard
    have ex := guard_entry s entryA
    have ey := guard_entry t entryB
    have bodyS := copy_entry ex
    have bodyT := copy_entry ey
    have body := iteration_public atStart bodyS.block bodyT.block
    have a := iteration_effect x bodyS
    have b := iteration_effect y bodyT
    have ready : x.pc = atByte base (xorBodyOffset + 0x2c) := by
      have nonempty : 0 < remainingBytes s := by omega
      have nz : s.reg 22#5 ≠ 0 := by
        intro zero
        simp [remainingBytes, zero] at nonempty
      change (execute [inputGuard] s).pc = _
      rw [input_guard, if_neg nz]
      change s.pc + 4#64 = _
      rw [pc]
      simp [atByte, xorBodyOffset, xorOffset, BitVec.add_assoc]
    have geometry : u.pc = atByte base (xorBodyOffset + 0x28) := by
      rw [a.pc, ready]
      simp [atByte, xorBodyOffset, xorOffset, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    have rest : n = (remainingBytes u + 63) / 64 := by
      have size : remainingBytes x = remainingBytes s := by
        change remainingBytes (execute [inputGuard] s) = _
        rw [input_guard]
        rfl
      rw [a.remaining, chunkLength, size]
      by_cases small : remainingBytes s ≤ 64
      · rw [Nat.min_eq_right small]
        omega
      · rw [Nat.min_eq_left (by omega)]
        omega
    have runA : execute (iterationPath x) x = u := (iteration_path bodyS ready).executed
    have runB : execute (iterationPath y) y = v := (iteration_path bodyT (atStart.pc.symm.trans ready)).executed
    have next := ih u v (advance ex a (iteration_even x bodyS)) (advance ey b (iteration_even y bodyT))
      (atStart.advance a b) rest geometry
    rw [chunksPath, chunksPath, List.append_assoc, List.append_assoc, observations_append [inputGuard] _ s,
      observations_append [inputGuard] _ t, header, observations_append (iterationPath x),
      observations_append (iterationPath y), body, runA, runB, next]

structure SameXorInputs (s t : CPU) : Prop where
  pc : s.pc = t.pc
  stack : s.reg 2#5 = t.reg 2#5
  key : s.reg 10#5 = t.reg 10#5
  nonce : s.reg 11#5 = t.reg 11#5
  source : s.reg 13#5 = t.reg 13#5
  target : s.reg 14#5 = t.reg 14#5
  count : s.reg 15#5 = t.reg 15#5
  link : s.reg 1#5 = t.reg 1#5

private theorem setup_addresses (s : CPU) :
    let u := streamSetup s
    u.pc = s.pc + 40#64 ∧ u.reg 2#5 = wrapperReserve s ∧ streamKey u = s.reg 10#5 ∧
      streamNonce u = s.reg 11#5 ∧ source u = s.reg 13#5 ∧ target u = s.reg 14#5 ∧
      remainingBytes u = (s.reg 15#5).toNat := by
  simp (config := { decide := true }) [streamSetup, setup_effect, streamKey, streamNonce, source, target,
    remainingBytes, wrapperReserve, Crypto.HMACSHA256.RISCV64.enteredFrame_reg,
    Crypto.HMACSHA256.RISCV64.enteredFrame_pc, BitVec.add_assoc, setPC_reg]
  exact Crypto.HMACSHA256.RISCV64.enteredFrame_sp .entry s

private theorem SameXorInputs.setup {s t : CPU} (h : SameXorInputs s t) : SameStreamState (streamSetup s) (streamSetup t) := by
  obtain ⟨a, b, c, d, e, f, g⟩ := setup_addresses s
  obtain ⟨a', b', c', d', e', f', g'⟩ := setup_addresses t
  exact ⟨a.trans ((congrArg (· + 40#64) h.pc).trans a'.symm),
    b.trans ((congrArg (· - 176#64) h.stack).trans b'.symm),
    c.trans (h.key.trans c'.symm), d.trans (h.nonce.trans d'.symm),
    e.trans (h.source.trans e'.symm), f.trans (h.target.trans f'.symm),
    g.trans ((congrArg BitVec.toNat h.count).trans g'.symm)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7400000 in
theorem xor_public_trace {base : Addr} {s t : CPU} (same : SameXorInputs s t)
    (a : XorEntry s) (b : XorEntry t) (pc : s.pc = atByte base xorBodyOffset) (aligned : base.toNat % 2 = 0) :
    observations (xorPath s) s = observations (xorPath t) t := by
  let u := streamSetup s
  let v := streamSetup t
  let len := (remainingBytes u + 63) / 64
  let x := runChunks len u
  let y := runChunks len v
  have entering := linear_observations xorEnter s t (by decide +kernel) same.pc (by
    rw [enter_data, enter_data]
    simp only [wrapperReserve, same.stack])
  have aux : SameStreamState u v := same.setup
  have fuel : len = (remainingBytes v + 63) / 64 := by rw [← aux.count]
  have ready : u.pc = atByte base (xorBodyOffset + 0x28) := by
    change (streamSetup s).pc = _
    rw [(setup_addresses s).1, pc]
    simp [atByte, xorBodyOffset, xorOffset, BitVec.add_assoc]
  have body := chunks_public len u v a.stream b.stream aux rfl ready
  have serialA : StreamResult u x := stream_body len u rfl a.stream
  have serialB : StreamResult v y := stream_body len v fuel b.stream
  have exeA := (chunks_path aligned len u a.stream rfl ready).executed
  have exeB := (chunks_path aligned len v b.stream fuel (aux.pc.symm.trans ready)).executed
  have leaving := linear_observations xorReturn x y (by decide +kernel)
    (serialA.pc.trans ((congrArg (· + 100#64) aux.pc).trans serialB.pc.symm))
    (by rw [return_data, return_data, serialA.stack, serialB.stack, aux.stack])
  have shapeS : xorPath s = xorEnter ++ (chunksPath len u ++ xorReturn) := by rw [xorPath, List.append_assoc]
  have shapeT : xorPath t = xorEnter ++ (chunksPath len v ++ xorReturn) := by
    change xorEnter ++ chunksPath ((remainingBytes v + 63) / 64) v ++ xorReturn = _
    rw [List.append_assoc, ← fuel]
  rw [shapeS, shapeT, observations_append xorEnter _ s, observations_append xorEnter _ t, entering,
    enter_effect s, enter_effect t]
  change _ ++ observations (chunksPath len u ++ xorReturn) u = _ ++ observations (chunksPath len v ++ xorReturn) v
  rw [observations_append (chunksPath len u), observations_append (chunksPath len v), body, exeA, exeB, leaving]

end Crypto.ChaCha20.RISCV64
