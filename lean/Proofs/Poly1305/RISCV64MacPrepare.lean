import Proofs.Poly1305.RISCV64MacCopy

namespace Crypto.Poly1305.RISCV64

open Crypto.RISCV64 (CPU Access Width)
open Crypto.ARM64.Imported (address_delta read8_of_cell read8_write8 cells_write8_outside)
open Crypto.HMACSHA256 (copy_offset_distance)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_byte writeWords_word writeWords_outside)

def macRemainder {base : Word} (call : MacInvocation base) : ByteArray :=
  call.message.bytes.extract (macFullLength call.message.bytes.size) call.message.bytes.size

theorem mac_remainder_size {base : Word} (call : MacInvocation base) :
    (macRemainder call).size = call.message.bytes.size % 16 := by
  rw [macRemainder, ByteArray.size_extract, Nat.min_self, macFullLength]
  exact Nat.mod_eq_sub_div_mul.symm

def macTailBuffer (s : CPU) : Word := macWorkspace s + 64#64

theorem mac_tail_address (s : CPU) : macTailBuffer s = (macStackRegion s).base + 96#64 := by
  rw [macTailBuffer, mac_workspace, BitVec.add_assoc]
  rfl

theorem word_distance (base : Word) (left right : Nat) :
    (base + BitVec.ofNat 64 left - (base + BitVec.ofNat 64 right)).toNat =
      (2 ^ 64 - right % 2 ^ 64 + left % 2 ^ 64) % 2 ^ 64 := by
  rw [Crypto.ARM64.Imported.bv_add_sub_add_left, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]

private theorem mac_tail_setup_data (s : CPU) :
    dataEvents macTailSetup s = [.write (macTailTarget s) .double, .write (macTailTarget s + 8#64) .double] := by
  simp [dataEvents, macTailSetup, macTailTarget, scalar, Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses,
    Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, BitVec.add_assoc]

private theorem mac_tail_args_data (s : CPU) :
    dataEvents macTailArgs s = [.write (macTailTarget s + s.reg 21#5) .byte,
      .write (macControl (s.reg 2#5)) .double, .write (macControl (s.reg 2#5) + 8#64) .double] := by
  simp (config := {decide := true}) [dataEvents, macTailArgs, macControlArgs, macControl, macTailTarget, scalar, Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses,
    Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, BitVec.add_assoc]
  rw [BitVec.add_comm (s.reg 21#5) 64#64]

private theorem macTailTarget_eq (s : CPU) (call : CPU) (stack : s.reg 2#5 = macWorkspace call) :
    macTailTarget s = macTailBuffer call := by rw [macTailTarget, stack, macTailBuffer]

structure MacTailSetup (base : Word) (call : MacInvocation base) (content : Arm64.Memory) (out : CPU) : Prop where
  pc : out.pc = callPC base .macTail
  stack : out.reg 2#5 = macWorkspace call.cpu
  target : out.reg 19#5 = (macTagRegion call.cpu).base
  stateArg : out.reg 10#5 = macWorkspace call.cpu
  sourceArg : out.reg 11#5 = macTailBuffer call.cpu
  controlArg : out.reg 12#5 = macFullControl call
  countWord : blocksCountWord out = 16#64
  padWord : blocksPadWord out = 0#64
  message : messageAt out.mem (macTailBuffer call.cpu) 16 = macTail (macRemainder call)
  frame : ∀ p, 32 ≤ (p - macTailBuffer call.cpu).toNat → out.mem.cells p = content.cells p

structure MacTailPrepTrace {base : Word} (call : MacInvocation base) (full : CPU)
    (events : List (List Access)) : Prop where
  trace :
    let guard := execute macTailGuard full
    let setup := execute macTailSetup guard
    let n := (macRemainder call).size
    let copied := execute (macTailCopies n) setup
    guard.pc = routineAddress base .authenticate + 0x50#64 ∧
    guard.reg 2#5 = macWorkspace call.cpu ∧
    setup.pc = routineAddress base .authenticate + 0x5c#64 ∧
    setup.reg 2#5 = macWorkspace call.cpu ∧
    setup.reg 7#5 = 0#64 ∧
    setup.reg 21#5 = BitVec.ofNat 64 n ∧
    macTailSource setup = (macPayloadRegion call.cpu call.message).base + BitVec.ofNat 64 (macFullLength call.message.bytes.size) ∧
    events = observations macTailGuard full ++ observations macTailSetup guard ++
      observations (macTailCopies n) setup ++ observations macTailArgs copied

attribute [local irreducible] execute

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6500000 in
theorem mac_prepare_tail {base : Word} (call : MacInvocation base) {full : CPU} {first : List (List Access)}
    (prior : LinkedReplay macRoutines base call.cpu first full) (state : MacFullResult base call full)
    (nonzero : 0 < (macRemainder call).size) :
    ∃ out events, LinkedReplay macRoutines base call.cpu (first ++ events) out ∧
      events.length ≤ 106 ∧ MacTailSetup base call full.mem out ∧ MacTailPrepTrace call full events := by
  let guard := execute macTailGuard full
  let n := (macRemainder call).size
  have rest : n = call.message.bytes.size % 16 := mac_remainder_size call
  have nSmall : n < 16 := by rw [rest]; omega
  have nFits : n < 2 ^ 64 := by omega
  have countNat : (full.reg 20#5).toNat = call.message.bytes.size := by
    rw [state.count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (length_fits call)]
  obtain ⟨guardMem, guardPC, gCount, gSP, gInput, gTag, gLength⟩ := mac_tail_guard_effect full
  have exactCount : guard.reg 21#5 = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    rw [gCount, remainder_mask, countNat, ← rest, BitVec.toNat_ofNat, Nat.mod_eq_of_lt nFits]
  have hasTail : full.reg 20#5 &&& 15#64 ≠ 0#64 := by
    intro empty
    have zero := congrArg BitVec.toNat empty
    rw [remainder_mask, countNat, ← rest] at zero
    exact (Nat.ne_of_gt nonzero) zero
  have pc : full.pc = routineAddress base .authenticate + 0x48#64 := by
    rw [state.pc, resume, callPC, BitVec.add_assoc]
    rfl
  have guardAt : guard.pc = routineAddress base .authenticate + 0x50#64 := by
    rw [guardPC, if_neg hasTail, pc, BitVec.add_assoc]
    rfl
  have workspace : guard.reg 2#5 = macWorkspace call.cpu := gSP.trans state.stack
  have dest : macTailTarget guard = macTailBuffer call.cpu := macTailTarget_eq guard call.cpu workspace
  have mac : CallRoutine.authenticate ∈ macRoutines := by simp [macRoutines]
  have code := call.code .authenticate mac
  have codeGrants := call.codeGrants .authenticate mac
  have guardData : DataGrants macTailGuard full := by apply data_grants_of_events; change ∀ a ∈ ([] : List Access), _; simp
  obtain ⟨gEvents, passed, gReplay⟩ := prior.fragment mac mac_fragments_checked.2.2.1 pc code codeGrants guardData
  have setupData : DataGrants macTailSetup guard := by
    apply data_grants_of_events
    rw [mac_tail_setup_data, dest, mac_tail_address]
    have align : ((macStackRegion call.cpu).base + 96#64).toNat % 8 = 0 :=
      aligned_add _ _ (mac_stack_aligned call) (by decide)
    have w0 := (passed.write_grant ((macStackRegion call.cpu).base + 96#64) 8).trans
      (call.stack_canWrite 96 8 (by decide))
    have w1 : guard.mem.canWrite ((macStackRegion call.cpu).base + 96#64 + 8#64) 8 = true := by
      rw [BitVec.add_assoc, passed.write_grant]
      exact call.stack_canWrite 104 8 (by decide)
    intro a member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · simp only [Access.permitted, Width.bytes, beq_iff_eq, Bool.and_eq_true]
      exact ⟨align, w0⟩
    · simp only [Access.permitted, Width.bytes, beq_iff_eq, Bool.and_eq_true]
      exact ⟨aligned_add _ _ align (by decide), w1⟩
  obtain ⟨prepEvents, prepared, setupReplay⟩ :=
    passed.fragment mac mac_fragments_checked.2.2.2.1 guardAt code codeGrants setupData
  let zero := execute macTailSetup guard
  obtain ⟨zMem, zPC, zSP, zIndex, zSource, zCount, zTag⟩ := mac_tail_setup_effect guard
  have zeroMem : zero.mem = writeWords full.mem (macTailBuffer call.cpu) (fun _ => 0#64) 2 := by
    rw [zMem, guardMem, dest]
    simp only [writeWords, Nat.reduceMul, BitVec.add_zero]
  have zeroPC : zero.pc = routineAddress base .authenticate + 0x5c#64 := by
    rw [zPC, guardAt, BitVec.add_assoc]
    rfl
  have zeroSP : zero.reg 2#5 = macWorkspace call.cpu := zSP.trans workspace
  have zeroDest : macTailTarget zero = macTailBuffer call.cpu := macTailTarget_eq zero call.cpu zeroSP
  have zeroSource : macTailSource zero =
      (macPayloadRegion call.cpu call.message).base + BitVec.ofNat 64 (macFullLength call.message.bytes.size) := by
    rw [zSource, gInput, state.source, gLength, fullLength_mask, countNat]
  have zeroCount : macTailCount zero = n := by
    rw [macTailCount, zCount, exactCount, BitVec.toNat_ofNat, Nat.mod_eq_of_lt nFits]
  have indexBound (i : Nat) (hi : i < n) : macFullLength call.message.bytes.size + i < call.message.bytes.size := by
    rw [rest, Nat.mod_eq_sub_div_mul] at hi
    unfold macFullLength
    omega
  have inputAway (i : Nat) (hi : i < n) :
      240 ≤ (macTailSource zero + BitVec.ofNat 64 i - (macStackRegion call.cpu).base).toNat := by
    rw [zeroSource, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact payload_away call _ (indexBound i hi)
  have apart (i : Nat) (hi : i < macTailCount zero) :
      16 ≤ (macTailSource zero + BitVec.ofNat 64 i - macTailTarget zero).toNat := by
    rw [zeroCount] at hi
    have distance := inputAway i hi
    rw [zeroDest, mac_tail_address, copy_offset_distance _ _ 96 (by omega)]
    omega
  have sourceRead (i : Nat) (hi : i < macTailCount zero) :
      zero.mem.canRead (macTailSource zero + BitVec.ofNat 64 i) 1 = true := by
    rw [zeroSource, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply prepared.read_grant
    apply call.payloadRead
    apply Crypto.ARM64.Imported.caller_region_contains_offset _ (payload_extent call)
    exact indexBound i (zeroCount ▸ hi)
  have targetWrite (i : Nat) (hi : i < macTailCount zero) :
      zero.mem.canWrite (macTailTarget zero + BitVec.ofNat 64 i) 1 = true := by
    rw [zeroDest, mac_tail_address, BitVec.add_assoc, ← BitVec.ofNat_add, prepared.write_grant]
    rw [zeroCount] at hi
    exact call.stack_canWrite (96 + i) 1 (by omega)
  obtain ⟨verified, image⟩ := prepared.keeps_code codeGrants code
  have positive : 0 < macTailCount zero := by rw [zeroCount]; exact nonzero
  have short : macTailCount zero < 16 := by rw [zeroCount]; exact nSmall
  have fits : n ≤ macTailCount zero := by rw [zeroCount]
  obtain ⟨copies, executed⟩ := mac_copy_replay zero n zeroPC image verified zIndex positive short fits apart sourceRead targetWrite
  let copied := execute (macTailCopies n) zero
  have copyResult := mac_copy_prefix zero n zIndex positive short fits apart
  have copiedPC : copied.pc = routineAddress base .authenticate + 0x72#64 := by
    rw [copyResult.pc, zeroCount, if_neg (Nat.lt_irrefl _), zeroPC, BitVec.add_assoc]
    rfl
  have copiedSP : copied.reg 2#5 = macWorkspace call.cpu := copyResult.stack.trans zeroSP
  have copiedDest : macTailTarget copied = macTailBuffer call.cpu := macTailTarget_eq copied call.cpu copiedSP
  have copiedCount : copied.reg 21#5 = BitVec.ofNat 64 n := copyResult.count.trans (zCount.trans exactCount)
  have front := prepared.append (executed.linked (r := .authenticate) mac)
  have control : macControl (copied.reg 2#5) = macFullControl call := by
    rw [copiedSP]; rfl
  have marker : DataGrants macTailArgs copied := by
    apply data_grants_of_events
    rw [mac_tail_args_data, copiedDest, copiedCount, mac_tail_address, BitVec.add_assoc, ← BitVec.ofNat_add,
      control, mac_control_address]
    intro access hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl
    · simp only [Access.permitted, Width.bytes, Nat.mod_one, beq_self_eq_true, Bool.true_and]
      rw [front.write_grant]
      exact call.stack_canWrite (96 + n) 1 (by omega)
    · simp only [Access.permitted, Width.bytes, beq_iff_eq, Bool.and_eq_true]
      exact ⟨aligned_add _ _ (mac_stack_aligned call) (by decide), (front.write_grant _ _).trans
        (call.stack_canWrite 112 8 (by decide))⟩
    · simp only [Access.permitted, Width.bytes, beq_iff_eq, Bool.and_eq_true]
      rw [BitVec.add_assoc]
      exact ⟨aligned_add _ _ (mac_stack_aligned call) (by decide), (front.write_grant _ _).trans
        (call.stack_canWrite 120 8 (by decide))⟩
  obtain ⟨suffix, run, last⟩ := front.fragment mac mac_fragments_checked.2.2.2.2.2.1 copiedPC code codeGrants marker
  obtain ⟨mem, pcOut, spOut, r10, r11, r12, r19⟩ := mac_tail_args_effect copied
  let out := execute macTailArgs copied
  let marked := copied.mem.write8 (macTailBuffer call.cpu + BitVec.ofNat 64 n) 1#8
  have memory : out.mem = writeWords marked (macFullControl call) (fun i => if i = 0 then 16#64 else 0#64) 2 := by
    rw [mem, copiedDest, copiedCount, control]
  have countWord : blocksCountWord out = 16#64 := by
    rw [blocksCountWord, r12, control, memory]
    simpa using writeWords_word marked (macFullControl call) (fun i => if i = 0 then 16#64 else 0#64)
      2 0 (by decide) (by decide)
  have padWord : blocksPadWord out = 0#64 := by
    rw [blocksPadWord, r12, control, memory]
    exact writeWords_word _ _ _ 2 1 (by decide) (by decide)
  have controlBase : macFullControl call = macTailBuffer call.cpu + 16#64 := by
    rw [mac_control_address, mac_tail_address, BitVec.add_assoc]; rfl
  have initialData : messageAt full.mem (macTailSource zero) n = macRemainder call := by
    have serial : messageAt full.mem (macTailSource zero) n =
        messageAt (macInitialMemory call) (macTailSource zero) n := by
      apply messageAt_congr
      intro i hi
      have away := inputAway i hi
      apply read8_of_cell
      refine (state.frame _ (by omega) ?_).trans (macFull_after_control call _ (by omega))
      rw [mac_workspace, copy_offset_distance _ _ 32 (by omega)]
      omega
    rw [serial, zeroSource, macRemainder, ← mac_initial_payload call, messageAt_extract, messageAt_size,
      Nat.min_self, rest, Nat.mod_eq_sub_div_mul]
    rfl
  have padded (i : Nat) (hi : i < 16) :
      zero.mem.read8 (macTailBuffer call.cpu + BitVec.ofNat 64 i) = 0#8 := by
    let lane : Fin 8 := ⟨i % 8, Nat.mod_lt _ (by decide)⟩
    have addr : macTailBuffer call.cpu + BitVec.ofNat 64 i =
        macTailBuffer call.cpu + BitVec.ofNat 64 (8 * (i / 8)) + BitVec.ofNat 64 lane.val := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
      dsimp [lane]
      omega
    rw [zeroMem, addr, writeWords_byte _ _ _ 2 (i / 8) lane (by omega) (by decide)]
    simp
  have bytes (i : Nat) (hi : i < 16) :
      out.mem.read8 (macTailBuffer call.cpu + BitVec.ofNat 64 i) =
        if i < n then full.mem.read8 (macTailSource zero + BitVec.ofNat 64 i) else if i = n then 1#8 else 0#8 := by
    have hits : (macTailBuffer call.cpu + BitVec.ofNat 64 i = macTailBuffer call.cpu + BitVec.ofNat 64 n) ↔ i = n := by
      rw [BitVec.add_right_inj, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt nFits]
    have away : 16 ≤ (macTailBuffer call.cpu + BitVec.ofNat 64 i - macFullControl call).toNat := by
      rw [controlBase, ← BitVec.sub_sub, address_delta, BitVec.toNat_sub, BitVec.toNat_ofNat]
      change 16 ≤ (2 ^ 64 - 16 + i % (2 ^ 64)) % (2 ^ 64)
      rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [memory, read8_of_cell _ (writeWords_outside _ _ _ 2 _ away)]
    simp only [marked, read8_write8, hits]
    by_cases less : i < n
    · rw [if_neg (by omega : i ≠ n), if_pos less, ← zeroDest, copyResult.bytes i less]
      apply read8_of_cell
      rw [zeroMem]
      apply writeWords_outside
      have away := apart i (zeroCount.symm ▸ less)
      rwa [zeroDest] at away
    · rw [if_neg less]
      by_cases equal : i = n
      · simp [equal]
      · rw [if_neg equal]
        have safe := copyResult.frame (macTailBuffer call.cpu + BitVec.ofNat 64 i) (by
          rw [zeroDest, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          omega)
        rw [read8_of_cell _ safe, if_neg equal]
        exact padded i hi
  have exactTail : messageAt out.mem (macTailBuffer call.cpu) 16 = macTail (macRemainder call) := by
    rw [← initialData]
    exact messageAt_macTail _ _ _ _ n nSmall bytes
  have copyCost (k : Nat) : (macTailCopies k).length = 6 * k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [macTailCopies, List.length_append, ih]
      change 6 * k + 6 = 6 * (k + 1)
      omega
  refine ⟨out, gEvents ++ prepEvents ++ copies ++ suffix, by simpa only [List.append_assoc] using run, ?_,
    ⟨?_, spOut.trans copiedSP, r19.trans (copyResult.tag.trans (zTag.trans (gTag.trans state.target))),
      r10.trans copiedSP, r11.trans copiedDest, r12.trans control, countWord, padWord, exactTail, ?_⟩, ?_⟩
  · rw [List.length_append, List.length_append, List.length_append, gReplay.event_count,
      setupReplay.event_count, executed.event_count, last.event_count, copyCost]
    change 2 + 5 + 6 * n + 9 ≤ 106
    omega
  · rw [pcOut, copiedPC, BitVec.add_assoc]
    rfl
  · intro p outside
    have apart : 16 ≤ (p - macFullControl call).toNat := by
      rw [controlBase, copy_offset_distance _ _ 16 (by omega)]
      omega
    rw [memory, writeWords_outside _ _ _ 2 _ apart]
    dsimp only [marked]
    rw [cells_write8_outside]
    · rw [copyResult.frame p (by rw [zeroDest]; omega), zeroMem]
      exact writeWords_outside _ _ _ 2 _ (by omega)
    · intro hit
      rw [hit, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt nFits] at outside
      omega
  · refine ⟨⟨guardAt, workspace, zeroPC, zeroSP, zIndex, zCount.trans exactCount, zeroSource, ?_⟩⟩
    rw [gReplay.observations_eq, setupReplay.observations_eq, executed.observations_eq, last.observations_eq]

end Crypto.Poly1305.RISCV64
