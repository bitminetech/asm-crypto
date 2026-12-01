import Proofs.Poly1305.RISCV64AeadMac

namespace Crypto.Poly1305.RISCV64

open Crypto.RISCV64 (CPU Reg Access Width)
open Crypto.ChaCha20 (atByte)

def expectedTagByte (s : CPU) : BitVec 8 := s.mem.read8 (s.reg 2#5 + 144#64 + s.reg 7#5)
def suppliedTagByte (s : CPU) : BitVec 8 := s.mem.read8 (s.reg 6#5 + s.reg 7#5)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem seal_tag_byte_effect (s : CPU) :
    let out := execute sealTagByte s
    out.pc = (if (s.reg 7#5 + 1#64).toNat < 16 then s.pc else s.pc + 24#64) ∧
    out.mem = s.mem.write8 (s.reg 6#5 + s.reg 7#5) (expectedTagByte s) ∧
    out.reg 7#5 = s.reg 7#5 + 1#64 := by
  simp (config := {decide := true}) [sealTagByte, execute, scalar, loadImmediate, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Width.load, Crypto.RISCV64.Width.store, Crypto.RISCV64.reg_zero,
    Crypto.RISCV64.Branch.taken, BitVec.ult_eq_decide, BitVec.add_assoc, expectedTagByte]
  all_goals split <;> simp_all (config := {decide := true}) [BitVec.add_comm (144#64), BitVec.add_assoc,
    Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.write]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem open_tag_byte_effect (s : CPU) :
    let out := execute openTagByte s
    out.pc = (if (s.reg 7#5 + 1#64).toNat < 16 then s.pc else s.pc + 32#64) ∧
    out.mem = s.mem ∧ out.reg 7#5 = s.reg 7#5 + 1#64 ∧
    out.reg 30#5 = s.reg 30#5 ||| ((expectedTagByte s).zeroExtend 64 ^^^ (suppliedTagByte s).zeroExtend 64) := by
  simp (config := {decide := true}) [openTagByte, execute, scalar, loadImmediate, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Width.load, Crypto.RISCV64.reg_zero, Crypto.RISCV64.Branch.taken,
    BitVec.ult_eq_decide, BitVec.add_assoc, expectedTagByte, suppliedTagByte]
  all_goals split <;> simp_all (config := {decide := true}) [BitVec.add_comm (144#64), BitVec.add_assoc,
    Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.write]

theorem open_tag_branch_effect (s : CPU) :
    let out := execute openTagBranch s
    out.pc = (if s.reg 30#5 = 0#64 then s.pc + 6#64 else s.pc + 36#64) ∧
      out.mem = s.mem ∧ out.reg 10#5 = 6#64 := by
  simp (config := {decide := true}) [openTagBranch, loadImmediate, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.reg_zero, Crypto.RISCV64.Branch.taken, BitVec.add_assoc]
  all_goals split <;> simp_all (config := {decide := true}) [Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put,
    Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.write, BitVec.add_assoc] <;> first | rfl | exact Crypto.RISCV64.reg_zero s

set_option maxHeartbeats 2100000 in
theorem seal_tag_byte_accesses (s : CPU) :
    dataEvents sealTagByte s = [.read (s.reg 2#5 + 144#64 + s.reg 7#5) .byte,
      .write (s.reg 6#5 + s.reg 7#5) .byte] := by
  simp (config := {decide := true}) [sealTagByte, scalar, loadImmediate, dataEvents, Op.accesses, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Op.accesses, BitVec.add_assoc, BitVec.add_comm (144#64)]

set_option maxHeartbeats 2100000 in
theorem open_tag_byte_accesses (s : CPU) :
    dataEvents openTagByte s = [.read (s.reg 2#5 + 144#64 + s.reg 7#5) .byte,
      .read (s.reg 6#5 + s.reg 7#5) .byte] := by
  simp (config := {decide := true}) [openTagByte, scalar, loadImmediate, dataEvents, Op.accesses, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Op.accesses, BitVec.add_assoc, BitVec.add_comm (144#64)]

def sealTagObservations (pc expected output index : Word) : List (List Access) :=
  [[.fetch pc 4], [.fetch (pc + 4#64) 4, .read (expected + index) .byte],
   [.fetch (pc + 8#64) 4], [.fetch (pc + 12#64) 4, .write (output + index) .byte],
   [.fetch (pc + 16#64) 2], [.fetch (pc + 18#64) 2], [.fetch (pc + 20#64) 4]]

def openTagObservations (pc expected supplied index : Word) : List (List Access) :=
  [[.fetch pc 4], [.fetch (pc + 4#64) 4, .read (expected + index) .byte],
   [.fetch (pc + 8#64) 4], [.fetch (pc + 12#64) 4, .read (supplied + index) .byte],
   [.fetch (pc + 16#64) 4], [.fetch (pc + 20#64) 4], [.fetch (pc + 24#64) 2],
   [.fetch (pc + 26#64) 2], [.fetch (pc + 28#64) 4]]

def tagLoopObservations (observe : Word → List (List Access)) (start : Nat) : Nat → List (List Access)
  | 0 => []
  | n + 1 => observe (BitVec.ofNat 64 start) ++ tagLoopObservations observe (start + 1) n

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7200000 in
theorem seal_tag_observations (s : CPU) :
    observations sealTagByte s = sealTagObservations s.pc (s.reg 2#5 + 144#64) (s.reg 6#5) (s.reg 7#5) := by
  simp (config := {decide := true}) [sealTagObservations, sealTagByte, observations, scalar, loadImmediate, Op.accesses, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Op.accesses, BitVec.add_assoc, BitVec.add_comm (144#64)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8500000 in
theorem open_tag_observations (s : CPU) :
    observations openTagByte s = openTagObservations s.pc (s.reg 2#5 + 144#64) (s.reg 6#5) (s.reg 7#5) := by
  simp (config := {decide := true}) [openTagObservations, openTagByte, observations, scalar, loadImmediate, Op.accesses, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Op.accesses, BitVec.add_assoc, BitVec.add_comm (144#64)]

private theorem compare_zero (acc : Word) (x y : BitVec 8) :
    (acc ||| (x.zeroExtend 64 ^^^ y.zeroExtend 64)) = 0#64 ↔ acc = 0#64 ∧ x = y := by
  have split := tag_compare_limbs acc (x.zeroExtend 64) 0#64 (y.zeroExtend 64)
  simp only [BitVec.xor_zero] at split
  rw [split]
  constructor
  · rintro ⟨zero, eq⟩
    refine ⟨zero, ?_⟩
    apply BitVec.eq_of_toNat_eq
    have values := congrArg BitVec.toNat eq
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth] at values
    have hx : x.toNat < 2 ^ 8 := x.isLt
    have hy : y.toNat < 2 ^ 8 := y.isLt
    rwa [Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64), Nat.mod_eq_of_lt (by omega : y.toNat < 2 ^ 64)] at values
  · rintro ⟨zero, eq⟩
    exact ⟨zero, congrArg (BitVec.zeroExtend 64) eq⟩

def tagMatchPrefix (m : Arm64.Memory) (expected supplied : Word) (n : Nat) : Prop :=
  ∀ i < n, m.read8 (atByte expected i) = m.read8 (atByte supplied i)

attribute [local irreducible] execute

set_option maxRecDepth 8192 in
set_option maxHeartbeats 11000000 in
theorem aead_compare_tag {base} (call : AeadInvocation base .openPacket)
    {s first} (prior : AeadReplay .openPacket base call.cpu first s)
    {n : Nat} (inside : n < 16)
    (pc : s.pc = routineAddress base .openPacket + 0xa6#64)
    (index : s.reg 7#5 = BitVec.ofNat 64 n)
    (matched : s.reg 30#5 = 0#64 ↔ tagMatchPrefix s.mem (s.reg 2#5 + 144#64) (s.reg 6#5) n)
    (read : ∀ i < 16, s.mem.canRead (atByte (s.reg 2#5 + 144#64) i) 1 = true ∧
      s.mem.canRead (atByte (s.reg 6#5) i) 1 = true) :
    ∃ out events, AeadReplay .openPacket base call.cpu (first ++ events) out ∧
      events.length = 9 * (16 - n) ∧ out.pc = routineAddress base .openPacket + 0xc6#64 ∧
      out.mem = s.mem ∧ out.reg 2#5 = s.reg 2#5 ∧ out.reg 6#5 = s.reg 6#5 ∧
      (out.reg 30#5 = 0#64 ↔ tagMatchPrefix s.mem (s.reg 2#5 + 144#64) (s.reg 6#5) 16) ∧
      (∀ r ∈ heldRegisters, out.reg r = s.reg r) ∧
      events = tagLoopObservations (openTagObservations s.pc (s.reg 2#5 + 144#64) (s.reg 6#5)) n (16 - n) := by
  let next := execute openTagByte s
  obtain ⟨headPC, memory, counter, acc⟩ := open_tag_byte_effect s
  change next.mem = s.mem at memory
  change next.pc = _ at headPC
  change next.reg 7#5 = _ at counter
  change next.reg 30#5 = _ at acc
  have sp : next.reg 2#5 = s.reg 2#5 := execute_keeps_register _ _ _ (by decide)
  have tag : next.reg 6#5 = s.reg 6#5 := execute_keeps_register _ _ _ (by decide)
  have keep (r : Reg) (member : r ∈ heldRegisters) : next.reg r = s.reg r :=
    execute_keeps_register _ _ _ (List.all_eq_true.mp
      (show heldRegisters.all (fun r => openTagByte.all (fun op => !(op.target == some r))) = true by decide) r member)
  have count : next.reg 7#5 = BitVec.ofNat 64 (n + 1) := by
    rw [counter, index, BitVec.ofNat_add]
  have permits : DataGrants openTagByte s := by
    apply data_grants_of_events
    rw [open_tag_byte_accesses, index]
    intro event member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · simp only [Access.permitted, Width.bytes, beq_iff_eq, Bool.and_eq_true]
      exact ⟨Nat.mod_one _, (read n inside).1⟩
    · simp only [Access.permitted, Width.bytes, beq_iff_eq, Bool.and_eq_true]
      exact ⟨Nat.mod_one _, (read n inside).2⟩
  have image : checkFragment decryptInstructions 0xa6 openTagByte = true := by
    decide +kernel
  obtain ⟨head, ran, replay⟩ := prior.fragment call image pc permits
  have headLength : head.length = 9 := replay.event_count
  have seen := replay.observations_eq.trans (open_tag_observations s)
  have agrees : next.reg 30#5 = 0#64 ↔ tagMatchPrefix next.mem (next.reg 2#5 + 144#64) (next.reg 6#5) (n + 1) := by
    rw [acc, compare_zero, matched, memory, sp, tag, expectedTagByte, suppliedTagByte, index]
    constructor
    · rintro ⟨before, current⟩ i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with left | rfl
      · exact before i left
      · exact current
    · intro full
      exact ⟨fun i hi => full i (by omega), full n (by omega)⟩
  have branch : next.pc = (if n + 1 < 16 then s.pc else s.pc + 32#64) := by
    rw [headPC, index, ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n + 1 < 2 ^ 64)]
  by_cases middle : n + 1 < 16
  · have again : next.pc = routineAddress base .openPacket + 0xa6#64 := by rw [branch, if_pos middle, pc]
    have reads : ∀ i < 16, next.mem.canRead (atByte (next.reg 2#5 + 144#64) i) 1 = true ∧
        next.mem.canRead (atByte (next.reg 6#5) i) 1 = true := by simpa only [memory, sp, tag] using read
    obtain ⟨out, tail, run, length, exit, mem, stack, ptr, ok, regs, seenTail⟩ :=
      aead_compare_tag call ran middle again count agrees reads
    refine ⟨out, head ++ tail, by simpa only [List.append_assoc] using run, ?_, exit,
      mem.trans memory, stack.trans sp, ptr.trans tag, ?_, fun r h => (regs r h).trans (keep r h), ?_⟩
    · rw [List.length_append, headLength, length]
      omega
    · change out.reg 30#5 = 0#64 ↔ tagMatchPrefix next.mem (next.reg 2#5 + 144#64) (next.reg 6#5) 16 at ok
      simpa only [memory, sp, tag] using ok
    · have step : 16 - n = (16 - (n + 1)) + 1 := by omega
      have nextAt : next.pc = s.pc := again.trans pc.symm
      rw [seen, seenTail, nextAt, sp, tag, index, step, tagLoopObservations]
  · have done : n + 1 = 16 := by omega
    refine ⟨next, head, ran, ?_, ?_, memory, sp, tag, ?_, keep, ?_⟩
    · omega
    · rw [branch, if_neg middle, pc, BitVec.add_assoc]
      rfl
    · simpa only [done, memory, sp, tag] using agrees
    · have last : 16 - n = 1 := by omega
      rw [seen, index, last, tagLoopObservations, tagLoopObservations, List.append_nil]
termination_by 16 - n

private theorem tag_address_neq (p : Word) (i j : Nat) (hi : i < 16) (hj : j < 16) (apart : i ≠ j) :
    atByte p i ≠ atByte p j := by
  intro eq
  apply apart
  have e := congrArg (fun q => (q - p).toNat) eq
  change (p + BitVec.ofNat 64 i - p).toNat = (p + BitVec.ofNat 64 j - p).toNat at e
  simp only [Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] at e
  exact e

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12500000 in
theorem aead_copy_tag {base} (call : AeadInvocation base .seal)
    {s first} (prior : AeadReplay .seal base call.cpu first s)
    {n : Nat} (inside : n < 16)
    (pc : s.pc = routineAddress base .seal + 0xac#64)
    (index : s.reg 7#5 = BitVec.ofNat 64 n)
    (read : ∀ i < 16, s.mem.canRead (atByte (s.reg 2#5 + 144#64) i) 1 = true)
    (write : ∀ i < 16, s.mem.canWrite (atByte (s.reg 6#5) i) 1 = true)
    (apart : ∀ i < 16, ∀ j < 16, atByte (s.reg 2#5 + 144#64) i ≠ atByte (s.reg 6#5) j) :
    ∃ out events, AeadReplay .seal base call.cpu (first ++ events) out ∧
      events.length = 7 * (16 - n) ∧ out.pc = routineAddress base .seal + 0xc4#64 ∧
      out.reg 2#5 = s.reg 2#5 ∧ out.reg 6#5 = s.reg 6#5 ∧
      (∀ i, n ≤ i → i < 16 → out.mem.read8 (atByte (s.reg 6#5) i) =
        s.mem.read8 (atByte (s.reg 2#5 + 144#64) i)) ∧
      (∀ p, (∀ i, n ≤ i → i < 16 → p ≠ atByte (s.reg 6#5) i) → out.mem.cells p = s.mem.cells p) ∧
      (∀ r ∈ heldRegisters, out.reg r = s.reg r) ∧
      events = tagLoopObservations (sealTagObservations s.pc (s.reg 2#5 + 144#64) (s.reg 6#5)) n (16 - n) := by
  let next := execute sealTagByte s
  let src := s.reg 2#5 + 144#64
  let dst := s.reg 6#5
  obtain ⟨headPC, memory, counter⟩ := seal_tag_byte_effect s
  change next.pc = _ at headPC
  change next.reg 7#5 = _ at counter
  change next.mem = s.mem.write8 (s.reg 6#5 + s.reg 7#5) (expectedTagByte s) at memory
  have written : next.mem = s.mem.write8 (atByte dst n) (s.mem.read8 (atByte src n)) := by
    rw [memory, expectedTagByte, index]
    rfl
  have original (i : Nat) (hi : i < 16) : next.mem.read8 (atByte src i) = s.mem.read8 (atByte src i) := by
    rw [written]
    exact Crypto.ARM64.Imported.read8_of_cell _
      (Crypto.ARM64.Imported.cells_write8_outside _ _ _ _ (apart i hi n inside))
  have atIndex : next.mem.read8 (atByte dst n) = s.mem.read8 (atByte src n) := by
    rw [written, Crypto.ARM64.Imported.read8_write8]
    simp
  have sp : next.reg 2#5 = s.reg 2#5 := execute_keeps_register _ _ _ (by decide)
  have pointer : next.reg 6#5 = s.reg 6#5 := execute_keeps_register _ _ _ (by decide)
  have keep (r : Reg) (member : r ∈ heldRegisters) : next.reg r = s.reg r :=
    execute_keeps_register _ _ _ (List.all_eq_true.mp
      (show heldRegisters.all (fun r => sealTagByte.all (fun op => !(op.target == some r))) = true by decide) r member)
  have stepCount : next.reg 7#5 = BitVec.ofNat 64 (n + 1) := by
    rw [counter, index, BitVec.ofNat_add]
  have grants : DataGrants sealTagByte s := by
    apply data_grants_of_events
    rw [seal_tag_byte_accesses, index]
    intro event member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · simp only [Access.permitted, Width.bytes, beq_iff_eq, Bool.and_eq_true]
      exact ⟨Nat.mod_one _, read n inside⟩
    · simp only [Access.permitted, Width.bytes, beq_iff_eq, Bool.and_eq_true]
      exact ⟨Nat.mod_one _, write n inside⟩
  have image : checkFragment encryptInstructions 0xac sealTagByte = true := by decide +kernel
  obtain ⟨head, ran, replay⟩ := prior.fragment call image pc grants
  have eventCount : head.length = 7 := replay.event_count
  have seen := replay.observations_eq.trans (seal_tag_observations s)
  have branch : next.pc = (if n + 1 < 16 then s.pc else s.pc + 24#64) := by
    rw [headPC, index, ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n + 1 < 2 ^ 64)]
  by_cases middle : n + 1 < 16
  · have again : next.pc = routineAddress base .seal + 0xac#64 := by rw [branch, if_pos middle, pc]
    have rights : AeadReplay .seal base s head next := .poly (replay.linked (by simp [aeadRoutines, aeadRoutine]))
    have readAgain (i : Nat) (hi : i < 16) : next.mem.canRead (atByte (next.reg 2#5 + 144#64) i) 1 = true := by
      rw [sp]
      exact (rights.memory_grants _ _).2 (read i hi)
    have writeAgain (i : Nat) (hi : i < 16) : next.mem.canWrite (atByte (next.reg 6#5) i) 1 = true := by
      rw [pointer, (rights.memory_grants _ _).1]
      exact write i hi
    have separated : ∀ i < 16, ∀ j < 16, atByte (next.reg 2#5 + 144#64) i ≠ atByte (next.reg 6#5) j := by
      simpa only [sp, pointer] using apart
    obtain ⟨out, rest, full, length, exit, stack, target, data, frame, regs, seenTail⟩ :=
      aead_copy_tag call ran middle again stepCount readAgain writeAgain separated
    refine ⟨out, head ++ rest, by simpa only [List.append_assoc] using full, ?_, exit,
      stack.trans sp, target.trans pointer, ?_, ?_, fun r h => (regs r h).trans (keep r h), ?_⟩
    · rw [List.length_append, eventCount, length]
      omega
    · intro i lo hi
      by_cases hit : i = n
      · subst i
        have preserved := frame (atByte dst n) (fun j loJ hiJ => by
          change atByte dst n ≠ atByte (next.reg 6#5) j
          rw [pointer]
          exact tag_address_neq dst n j inside hiJ (by omega))
        exact (Crypto.ARM64.Imported.read8_of_cell _ preserved).trans atIndex
      · have more := data i (by omega) hi
        change out.mem.read8 (atByte (next.reg 6#5) i) =
          next.mem.read8 (atByte (next.reg 2#5 + 144#64) i) at more
        rw [pointer, sp] at more
        exact more.trans (original i hi)
    · intro p away
      have stays := frame p (fun j lo hi => by rw [pointer]; exact away j (by omega) hi)
      rw [stays, written]
      exact Crypto.ARM64.Imported.cells_write8_outside _ _ _ _ (away n (by omega) inside)
    · have step : 16 - n = (16 - (n + 1)) + 1 := by omega
      have nextAt : next.pc = s.pc := again.trans pc.symm
      rw [seen, seenTail, nextAt, sp, pointer, index, step, tagLoopObservations]
  · have finish : n + 1 = 16 := by omega
    refine ⟨next, head, ran, ?_, ?_, sp, pointer, ?_, ?_, keep, ?_⟩
    · omega
    · rw [branch, if_neg middle, pc, BitVec.add_assoc]
      rfl
    · intro i lo hi
      have same : i = n := by omega
      subst i
      exact atIndex
    · intro p away
      rw [written]
      exact Crypto.ARM64.Imported.cells_write8_outside _ _ _ _ (away n (by omega) inside)
    · have last : 16 - n = 1 := by omega
      rw [seen, index, last, tagLoopObservations, tagLoopObservations, List.append_nil]
termination_by 16 - n

end Crypto.Poly1305.RISCV64
