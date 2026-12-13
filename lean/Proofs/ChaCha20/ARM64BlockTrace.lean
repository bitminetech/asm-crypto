import Proofs.ChaCha20.ARM64BlockPublic

namespace Crypto.ChaCha20.ARM64

open Crypto.ARM64.Imported
open Crypto.Keccak256.ARM64 (isReturn successors step_target)
open Crypto.HMACSHA256.ARM64 (writeWords_word)

private def readsSpills (off : Nat) : Bool := decide (12 ≤ off ∧ off ≤ 0x278)

private def readOnly : Arm64.Instr → Bool
  | .str .. | .stp .. => false
  | _ => true

private def traceSite (off : Nat) (i : Arm64.Instr) : Bool :=
  blockPublicSite (off, i) &&
    (!((spillingPointer i).isSome) || readsSpills off) &&
    (successors off i).all (fun next =>
      decide (12 ≤ next ∧ next % 4 = 0) &&
        (!readsSpills next || (readsSpills off && readOnly i && stackPreservingInstruction i)))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 29000000 in
private theorem decoded_trace_sites : ∀ idx : Fin 167,
    ((decodeOffset (12 + 4 * idx.val)).map (traceSite (12 + 4 * idx.val))).getD false = true := by
  decide +kernel

private theorem trace_site {off : Nat} (fit : off < blockSize) (start : 12 ≤ off) (aligned : off % 4 = 0) :
    ∃ i, decodeOffset off = some i ∧ traceSite off i = true := by
  have range : off < 680 := fit
  let idx : Fin 167 := ⟨(off - 12) / 4, by omega⟩
  have address : 12 + 4 * idx.val = off := by dsimp [idx]; omega
  have decoded := decoded_trace_sites idx
  rw [address] at decoded
  cases found : decodeOffset off with
  | none => simp [found] at decoded
  | some i => exact ⟨i, rfl, by simpa only [found, Option.map_some, Option.getD_some] using decoded⟩

set_option maxRecDepth 8192 in
private theorem readonly_memory (i : Arm64.Instr) (s : Arm64.State)
    (allowed : permittedInstruction i = true) (read : readOnly i = true) : (execute i s).mem = s.mem := by
  cases i <;> simp only [permittedInstruction, readOnly, reduceCtorEq] at allowed read
  all_goals
    simp only [execute, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.execLogicalImm,
      Arm64.execMoveWide, Arm64.execBitfield, Arm64.execLogicalShift, Arm64.execAddSubShift,
      Arm64.execAddSubExt, Arm64.execDataProc1, Arm64.execLdr, Arm64.execLdp]
  all_goals repeat' split
  all_goals try rfl
  all_goals rename_i update
  all_goals try cases update <;> rfl

private def returnLast : List Arm64.Instr → Bool
  | [] | [_] => true
  | i :: head :: tail => !isReturn i && returnLast (head :: tail)

private def afterSpillPath := loadCode ++ loopPath 10 ++ (feedCode ++ storesCode ++ returnCode)

set_option maxRecDepth 32768 in
private theorem returns_last : returnLast afterSpillPath = true := by decide +kernel

theorem Replay.running {base : Address} {s t : Arm64.State} {code : List Arm64.Instr}
    {obs : List InstructionObservation} (run : Replay base s code obs t) : s.status = .Running := by
  cases run with
  | nil _ h => exact h
  | step h _ _ => exact h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem suffix_public {base : Address} {s t sEnd tEnd : Arm64.State}
    {code : List Arm64.Instr} {left right : List InstructionObservation}
    (a : Replay base s code left sEnd) (b : Replay base t code right tEnd)
    (ordinary : code.all permittedInstruction = true) (returns : returnLast code = true)
    {off : Nat} (atPC : s.pc = base + BitVec.ofNat 64 off)
    (below : off < blockSize) (after : 12 ≤ off) (aligned : off % 4 = 0)
    (loaded : BlockLoaded base s.mem)
    (same : BlockPublicAt off s t) (spilled : readsSpills off = true → PublicSpills s t) :
    left = right := by
  induction a generalizing t tEnd right off with
  | nil => cases b; rfl
  | @step s out i tail events _ fetched following ih =>
    cases b with
    | step _ _ rest =>
      obtain ⟨decoded, parsed, policy⟩ := trace_site below after aligned
      have actual : i = decoded :=
        Option.some.inj (fetched.symm.trans (fetch_prefix_loaded loaded atPC (by have : off < 680 := below; omega)
          (by have : off < 680 := below; change off + 4 ≤ 680; omega) parsed))
      subst decoded
      simp only [traceSite, Bool.and_eq_true, Bool.or_eq_true, blockPublicSite] at policy
      have obs := block_observation policy.1.1.1 same following.running rest.running
      cases tail with
      | nil => cases following; cases rest; simp [obs]
      | cons j tail =>
        have noReturn : isReturn i = false := by
          cases check : isReturn i <;> simp [returnLast, check] at returns ⊢
        have allowed := List.all_eq_true.mp ordinary i List.mem_cons_self
        obtain ⟨next, edge, atNext⟩ := step_target atPC allowed noReturn following.running
        have transition := List.all_eq_true.mp policy.1.1.2 next edge
        have grants := List.all_eq_true.mp policy.2 next edge
        simp only [Bool.and_eq_true, decide_eq_true_eq] at transition grants
        have publicNext := block_transfer transition.2 same
          (fun h => spilled (by simpa [h] using policy.1.2)) obs following.running rest.running
        have savedNext (needed : readsSpills next = true) : PublicSpills (execute i s) (execute i t) := by
          have keep := grants.2
          simp only [needed, Bool.not_true, Bool.false_or, Bool.and_eq_true] at keep
          intro slot hs
          have leftStack : (execute i s).sp = s.sp := stack_preserving_sp i s keep.2
          have rightStack : (execute i t).sp = t.sp := stack_preserving_sp i t keep.2
          rw [readonly_memory i s allowed keep.1.2, readonly_memory i t allowed keep.1.2,
            leftStack, rightStack]
          exact spilled keep.1.1 slot hs
        have permittedTail : (j :: tail).all permittedInstruction = true :=
          (Bool.and_eq_true_iff.mp ordinary).2
        have returnsTail : returnLast (j :: tail) = true :=
          (Bool.and_eq_true_iff.mp returns).2
        have remaining := ih rest permittedTail returnsTail
          atNext transition.1 grants.1.1 grants.1.2 (permitted_codeLoaded i allowed s loaded) publicNext savedNext
        exact congrArg₂ List.cons obs remaining

theorem Replay.split {base : Address} {s out : Arm64.State} {code : List Arm64.Instr}
    (front : List Arm64.Instr) {obs : List InstructionObservation}
    (path : Replay base s (front ++ code) obs out) :
    ∃ first later, obs = first ++ later ∧
      Replay base s front first (runDecoded front s) ∧
      Replay base (runDecoded front s) code later out := by
  induction front generalizing s obs with
  | nil => exact ⟨[], obs, rfl, .nil s path.running, path⟩
  | cons i tail ih =>
    cases path with
    | step live fetch rest =>
      obtain ⟨first, later, events, before, after⟩ := ih rest
      exact ⟨_, later, congrArg (List.cons _) events, .step live fetch before, after⟩

private theorem spill_frame_aligned (s : Arm64.State) (aligned : s.spAligned = true) :
    (frameBase s &&& 15#64 == 0#64) = true := by
  have low (p : Address) : (p &&& 15#64).toNat = p.toNat % 16 := by
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod p.toNat 4
  have entry := congrArg BitVec.toNat (beq_iff_eq.mp aligned)
  rw [low] at entry
  change s.sp.toNat % 16 = 0 at entry
  apply beq_iff_eq.mpr
  apply BitVec.eq_of_toNat_eq
  rw [low, frameBase, BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2 ^ 64)]
  change (2 ^ 64 - 32 + s.sp.toNat) % 16 = 0
  omega

structure SameBlockAddresses (s t : Arm64.State) : Prop where
  stack : s.sp = t.sp
  key : key s = key t
  counter : counterPtr s = counterPtr t
  nonce : nonce s = nonce t
  output : destination s = destination t
  link : s.readReg64 .lr = t.readReg64 .lr

private theorem saved_public (s t : Arm64.State) (same : SameBlockAddresses s t)
    (sEntry : BlockEntry s) (tEntry : BlockEntry t) (pc : s.pc = t.pc) :
    BlockPublicAt 12 (runDecoded saveCode s) (runDecoded saveCode t) ∧
      PublicSpills (runDecoded saveCode s) (runDecoded saveCode t) := by
  rw [save_effect s (spill_frame_aligned s sEntry.aligned) sEntry.stackWrite,
    save_effect t (spill_frame_aligned t tEntry.aligned) tEntry.stackWrite]
  have stack : frameBase s = frameBase t := congrArg (· - 32#64) same.stack
  refine ⟨⟨congrArg (· + 12#64) pc, stack, ?_, ?_⟩, ?_⟩
  · intro r visible
    have view : r.toNat = 0 ∨ r.toNat = 1 ∨ r.toNat = 2 ∨ r.toNat = 30 := by
      simp [blockPublicGPR] at visible
      tauto
    rcases view with r0 | r1 | r2 | r30
    · have eq : r = 0#5 := BitVec.eq_of_toNat_eq r0
      subst r
      exact same.key
    · have eq : r = 1#5 := BitVec.eq_of_toNat_eq r1
      subst r
      exact same.counter
    · have eq : r = 2#5 := BitVec.eq_of_toNat_eq r2
      subst r
      exact same.nonce
    · have eq : r = 30#5 := BitVec.eq_of_toNat_eq r30
      subst r
      exact same.link
  · intro impossible
    contradiction
  · intro off needed
    have slots (k : Nat) (fit : k < 4) :
        (savedMemory s).read64 (frameBase s + BitVec.ofNat 64 (8 * k)) = savedArgument s k :=
      writeWords_word s.mem _ _ 4 k fit (by decide)
    have slots' (k : Nat) (fit : k < 4) :
        (savedMemory t).read64 (frameBase t + BitVec.ofNat 64 (8 * k)) = savedArgument t k :=
      writeWords_word t.mem _ _ 4 k fit (by decide)
    rcases needed with rfl | rfl | rfl | rfl
    · exact ((slots 0 (by decide)).trans same.key).trans (slots' 0 (by decide)).symm
    · exact ((slots 1 (by decide)).trans same.counter).trans (slots' 1 (by decide)).symm
    · exact ((slots 2 (by decide)).trans same.nonce).trans (slots' 2 (by decide)).symm
    · exact ((slots 3 (by decide)).trans same.output).trans (slots' 3 (by decide)).symm

private theorem spill_observations {base : Address} {s t : Arm64.State} {xs ys : List InstructionObservation}
    (first : Replay base s saveCode xs (runDecoded saveCode s))
    (second : Replay base t saveCode ys (runDecoded saveCode t)) (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    xs = ys := by
  change Replay base s (_ :: _ :: _ :: []) xs _ at first
  change Replay base t (_ :: _ :: _ :: []) ys _ at second
  cases first with
  | step _ _ restS =>
    cases second with
    | step _ _ restT =>
      have before := sp_immediate_observation_eq .SUB 32#12 false s t pc sp
      have middlePC := congrArg InstructionObservation.nextPC before
      have middleSP := congrArg InstructionObservation.nextSP before
      cases restS with
      | step _ _ endS =>
        cases restT with
        | step _ _ endT =>
          have middle := ordinary_observation_eq (.stp .W64 .x0 .x1 (.Offset .sp 0)) _ _
            (by decide +kernel) middlePC middleSP (by
            intro r h
            simp [accessRegisters, addressRegisters] at h
            subst r
            exact middleSP) trivial endS.running endT.running
          have endPC := congrArg InstructionObservation.nextPC middle
          have endSP := congrArg InstructionObservation.nextSP middle
          cases endS with
          | step _ _ nilS =>
            cases endT with
            | step _ _ nilT =>
              have last := ordinary_observation_eq (.stp .W64 .x2 .x3 (.Offset .sp 16)) _ _
                (by decide +kernel) endPC endSP (by
                intro r h
                simp [accessRegisters, addressRegisters] at h
                subst r
                exact endSP) trivial nilS.running nilT.running
              cases nilS
              cases nilT
              exact congrArg₂ List.cons before (congrArg₂ List.cons middle (congrArg (fun e => [e]) last))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6500000 in
theorem block_public_trace_prefix {base : Address} (s t : Arm64.State) (sEntry : BlockEntry s)
    (tEntry : BlockEntry t) (same : SameBlockAddresses s t)
    (sPC : s.pc = base) (tPC : t.pc = base) (loaded : BlockLoaded base s.mem)
    {left right : List InstructionObservation}
    (a : Replay base s blockPath left (runBlock s)) (b : Replay base t blockPath right (runBlock t)) :
    left = right := by
  have pieces : blockPath = saveCode ++ afterSpillPath := by
    simp only [blockPath, afterSpillPath, List.append_assoc]
  rw [pieces] at a b
  obtain ⟨before, after, sEvents, sPrefix, sSuffix⟩ := a.split saveCode
  obtain ⟨first, rest, tEvents, tPrefix, tSuffix⟩ := b.split saveCode
  have pc := sPC.trans tPC.symm
  have initial := spill_observations sPrefix tPrefix pc same.stack
  have ⟨atResume, spills⟩ := saved_public s t same sEntry tEntry pc
  have atCode : (runDecoded saveCode s).pc = base + BitVec.ofNat 64 12 := by
    rw [save_effect s (spill_frame_aligned s sEntry.aligned) sEntry.stackWrite, pc_set_pc, sPC] <;> rfl
  have savesAllowed : saveCode.all permittedInstruction = true := by decide +kernel
  have suffixAllowed : afterSpillPath.all permittedInstruction = true := by
    have all := block_path_permitted
    rwa [pieces, List.all_append, savesAllowed, Bool.true_and] at all
  have agree := suffix_public sSuffix tSuffix suffixAllowed returns_last atCode (by decide)
    (by decide) (by decide) (sPrefix.prefix_loaded_after savesAllowed loaded) atResume (fun _ => spills)
  rw [sEvents, tEvents, initial, agree]

theorem block_public_trace {base : Address} (s t : Arm64.State) (sEntry : BlockEntry s)
    (tEntry : BlockEntry t) (same : SameBlockAddresses s t)
    (sPC : s.pc = base) (tPC : t.pc = base) (loaded : (program base).CodeLoaded s.mem)
    {left right : List InstructionObservation}
    (a : Replay base s blockPath left (runBlock s)) (b : Replay base t blockPath right (runBlock t)) :
    left = right :=
  block_public_trace_prefix s t sEntry tEntry same sPC tPC (block_loaded_of_full loaded) a b

end Crypto.ChaCha20.ARM64
