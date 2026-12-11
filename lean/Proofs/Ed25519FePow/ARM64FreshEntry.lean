import Proofs.Ed25519FePow.ARM64LinkedRound
import Proofs.Ed25519PublicKey.ARM64AddressGeometry

namespace Crypto.Ed25519.FePow.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded caller_region_read caller_region_write)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)
open Crypto.Poly1305.ARM64 (enter_caller run_append reserveLocals)
open Crypto.HMACSHA256.ARM64 (enteredState)

open Crypto.X25519.Add (Words)
open Crypto.X25519.Add.ARM64 (readWords storeWords)
open Crypto.Ed25519.FeMul.ARM64 (nthWord)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open EthLib.Base.ByteOrder (toLE)

private structure SeedAccess (s : State) : Prop where
  aligned : s.spAligned = true
  read : ∀ i : Fin 4, s.mem.canRead (s.readReg64 .x0 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  write : ∀ i : Fin 8, s.mem.canWrite (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true

theorem readStoredWords (m : Arm64.Memory) (p : Word) (w : Words) :
    readWords (storeWords m p w) p = w := by
  have writes : storeWords m p w = writeWords m p (nthWord w) 4 := by
    simp [storeWords, writeWords, nthWord]
  have word (i : Fin 4) :
      (storeWords m p w).read64 (p + BitVec.ofNat 64 (8 * i.val)) = nthWord w i.val := by
    rw [writes]
    exact writeWords_word _ _ _ 4 i.val i.isLt (by decide)
  have a : (storeWords m p w).read64 p = w.low := by simpa [nthWord] using word 0
  have b : (storeWords m p w).read64 (p + 8) = w.midLow := word 1
  have c : (storeWords m p w).read64 (p + 16) = w.midHigh := word 2
  have d : (storeWords m p w).read64 (p + 24) = w.high := word 3
  unfold readWords
  rw [a, b, c, d]

private def seedPointers : List Instr :=
  [.logicalShift .W64 .ORR .x19 .xzr .x2 .LSL 0, .logicalShift .W64 .ORR .x21 .xzr .x1 .LSL 0]

private def seedInput : List Instr :=
  [.ldp .W64 false .x9 .x10 (.Offset .x0 0), .ldp .W64 false .x11 .x12 (.Offset .x0 16#64),
    .stp .W64 .x9 .x10 (.Offset .sp 0), .stp .W64 .x11 .x12 (.Offset .sp 16#64)]

private def seedAccumulator : List Instr :=
  [.moveWide .W64 .MOVZ .x9 1#16 0, .stp .W64 .x9 .xzr (.Offset .sp 32#64),
    .stp .W64 .xzr .xzr (.Offset .sp 48#64)]

private def seedCounter : List Instr := [.moveWide .W64 .MOVZ .x20 254#16 0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem input_control (s : State) (access : SeedAccess s) :
    let out := runDecoded seedInput s
    out.status = s.status ∧ out.pc = s.pc + 16#64 ∧ out.sp = s.sp ∧ out.mem = storeWords s.mem s.sp (readWords s.mem (s.readReg64 .x0)) := by
  have r0 := access.read 0
  have r1 := access.read 1
  have r2 := access.read 2
  have r3 := access.read 3
  have w0 := access.write 0
  have w1 := access.write 1
  have w2 := access.write 2
  have w3 := access.write 3
  have aligned := access.aligned
  unfold State.spAligned at aligned
  simp (config := {decide := true}) [State.readReg64, RegFile.read]
    at r0 r1 r2 r3 w0 w1 w2 w3
  simp (config := {decide := true}) [seedInput, runDecoded, readWords, storeWords, execInstWithSvc, execLdp, execStp,
    evalAddrMode, State.spAligned, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    State.readReg64, State.writeReg64, State.writeReg, State.readReg, State.setMem, State.advancePC,
    RegFile.read, RegFile.write, Memory.readSized, Memory.writeSized, aligned, r0, r1, r2, r3,
    w0, w1, w2, w3, BitVec.add_assoc]

private theorem seed_permissions (code : List Instr) (s : State)
    (localForms : code.all Crypto.Poly1305.ARM64.localInstruction = true) :
    (runDecoded code s).mem.perm = s.mem.perm := by
  induction code generalizing s with
  | nil => rfl
  | cons op suffix ih =>
    have forms := Bool.and_eq_true_iff.mp localForms
    change (runDecoded suffix (execInstWithSvc noSyscalls op s)).mem.perm = _
    rw [ih _ forms.2]
    exact funext (Crypto.Poly1305.ARM64.local_permissions op forms.1 s)

private theorem seedAccumulator_write (s : State) (access : SeedAccess s) (i : Fin 8) :
    (runDecoded seedInput s).mem.canWrite ((runDecoded seedInput s).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  rw [show (runDecoded seedInput s).sp = s.sp from (input_control s access).2.2.1]
  simpa only [Memory.canWrite, Memory.allPerm, seed_permissions seedInput s (by decide +kernel)] using access.write i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private def oneWords : Words := ⟨1#64, 0#64, 0#64, 0#64⟩

private theorem accumulator_control (s : State) (aligned : s.spAligned = true)
    (w0 : s.mem.canWrite (s.sp + 32#64) 8 = true) (w1 : s.mem.canWrite (s.sp + 40#64) 8 = true)
    (w2 : s.mem.canWrite (s.sp + 48#64) 8 = true) (w3 : s.mem.canWrite (s.sp + 56#64) 8 = true) :
    let out := runDecoded seedAccumulator s
    out.status = s.status ∧ out.pc = s.pc + 12#64 ∧ out.sp = s.sp ∧
      out.mem = storeWords s.mem (s.sp + 32#64) oneWords := by
  unfold State.spAligned at aligned
  simp (config := {decide := true}) [seedAccumulator, oneWords, storeWords, runDecoded, execInstWithSvc, execMoveWide,
    execStp, evalAddrMode, State.spAligned, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    State.readReg64, State.writeReg64, State.writeReg, State.readReg, State.setMem, State.advancePC,
    RegFile.read, RegFile.write, Memory.writeSized, aligned, w0, w1, w2, w3, BitVec.add_assoc]

private theorem pointers_pc (s : State) : (runDecoded seedPointers s).pc = s.pc + 8#64 := by
  change s.pc + 4#64 + 4#64 = _
  rw [BitVec.add_assoc]
  rfl

set_option maxRecDepth 8192 in
private theorem setup_control (s : State) (access : SeedAccess s) :
    let out := runDecoded powerSetup s
    out.status = s.status ∧ out.pc = s.pc + 40#64 ∧ out.readReg64 .x20 = 254#64 ∧
      out.readReg64 .x21 = s.readReg64 .x1 ∧ out.readReg64 .x19 = s.readReg64 .x2 := by
  let moved := runDecoded seedPointers s
  let copied := runDecoded seedInput moved
  let acc := runDecoded seedAccumulator copied
  let done := runDecoded seedCounter acc
  have shape : powerSetup = seedPointers ++ seedInput ++ seedAccumulator ++ seedCounter := rfl
  have movedAccess : SeedAccess moved := ⟨access.aligned, access.read, access.write⟩
  have input := input_control moved movedAccess
  have loc := seedAccumulator_write moved movedAccess
  have align : copied.spAligned = true := by
    unfold State.spAligned
    rw [show copied.sp = moved.sp from input.2.2.1]
    exact access.aligned
  have seeded := accumulator_control copied align (loc 4) (loc 5) (loc 6) (loc 7)
  have regFrame := decoded_register_frame (fun r => r == 19 || r == 21)
    (seedInput ++ seedAccumulator ++ seedCounter) moved (by decide +kernel)
  have keep (r : BitVec 5) (ok : r.toNat == 19 || r.toNat == 21) :
      done.readReg64 (.gpr r) = moved.readReg64 (.gpr r) := by
    simpa only [run_append] using regFrame.regs r ok
  have ptrs : moved.readReg64 .x21 = s.readReg64 .x1 ∧ moved.readReg64 .x19 = s.readReg64 .x2 := by
    simp (config := {decide := true}) [moved, seedPointers, runDecoded, execInstWithSvc,
      execLogicalShift, evalLogical, shiftVal, shift64, State.readReg64, State.writeReg64, State.writeReg,
      State.readReg, State.advancePC, RegFile.read, RegFile.write]
  rw [shape]
  simp only [run_append]
  change done.status = s.status ∧ done.pc = s.pc + 40#64 ∧ done.readReg64 .x20 = 254#64 ∧
    done.readReg64 .x21 = s.readReg64 .x1 ∧ done.readReg64 .x19 = s.readReg64 .x2
  refine ⟨seeded.1.trans input.1, ?_, rfl, (keep 21 (by decide)).trans ptrs.1, (keep 19 (by decide)).trans ptrs.2⟩
  change acc.pc + 4#64 = _
  rw [show acc.pc = _ from seeded.2.1, show copied.pc = _ from input.2.1,
    show moved.pc = _ from pointers_pc s, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
  rfl

private theorem setup_memory (s : State) (access : SeedAccess s) :
    let ready := runDecoded powerSetup s
    ready.sp = s.sp ∧
      ready.mem = storeWords (storeWords s.mem s.sp (readWords s.mem (s.readReg64 .x0)))
        (s.sp + 32#64) oneWords := by
  let moved := runDecoded seedPointers s
  let copied := runDecoded seedInput moved
  let one := runDecoded seedAccumulator copied
  have movedAccess : SeedAccess moved := ⟨access.aligned, access.read, access.write⟩
  have copiedEffect := input_control moved movedAccess
  have sp : copied.sp = s.sp := copiedEffect.2.2.1
  have placed : copied.mem = storeWords s.mem s.sp (readWords s.mem (s.readReg64 .x0)) :=
    copiedEffect.2.2.2
  have loc := seedAccumulator_write moved movedAccess
  have aligned : copied.spAligned = true := by unfold State.spAligned; rw [sp]; exact access.aligned
  have effect := accumulator_control copied aligned (loc 4) (loc 5) (loc 6) (loc 7)
  have shape : powerSetup = seedPointers ++ seedInput ++ seedAccumulator ++ seedCounter := rfl
  rw [shape]
  simp only [run_append]
  change one.sp = s.sp ∧ one.mem = _
  exact ⟨effect.2.2.1.trans sp,
    effect.2.2.2.trans (congrArg₂ (fun m p => storeWords m (p + 32#64) oneWords) placed sp)⟩

theorem storeWords_outside (mem : Memory) (p address : Word) (w : Words)
    (apart : 32 ≤ (address - p).toNat) : (storeWords mem p w).cells address = mem.cells address := by
  have writes : storeWords mem p w = writeWords mem p (nthWord w) 4 := by simp [storeWords, writeWords, nthWord]
  rw [writes]
  exact writeWords_outside _ _ _ 4 _ apart

section Values

attribute [local irreducible] runDecoded

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem setup_value (s : State) (access : SeedAccess s) :
    let ready := runDecoded powerSetup s
    accumulator ready = toLE 32 1 ∧ input ready = fieldAt s (s.readReg64 .x0) := by
  let copied := storeWords s.mem s.sp (readWords s.mem (s.readReg64 .x0))
  obtain ⟨sp, memory⟩ := setup_memory s access
  constructor
  · unfold accumulator fieldAt
    rw [sp, memory, readStoredWords]
    decide +kernel
  · unfold input fieldAt
    rw [sp, memory]
    have word (off : Fin 4) :
        (storeWords copied (s.sp + 32#64) oneWords).read64 (s.sp + BitVec.ofNat 64 (8 * off.val)) =
        copied.read64 (s.sp + BitVec.ofNat 64 (8 * off.val)) := by
      apply read64_eq_of_cells
      intro j
      apply storeWords_outside
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have delta (x y : Word) : x + y - (x + 32#64) = y - 32#64 := by bv_omega
      rw [delta]
      have bound : 8 * off.val + j.val < 32 := by have := off.isLt; have := j.isLt; omega
      have offset : (BitVec.ofNat 64 (8 * off.val + j.val)).toNat = 8 * off.val + j.val :=
        Nat.mod_eq_of_lt (by omega)
      rw [BitVec.toNat_sub, offset]
      change 32 ≤ (2 ^ 64 - 32 + (8 * off.val + j.val)) % 2 ^ 64
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    have intact : readWords (storeWords copied (s.sp + 32#64) oneWords) s.sp = readWords copied s.sp := by
      have a : (storeWords copied (s.sp + 32#64) oneWords).read64 s.sp = copied.read64 s.sp := by
        simpa only [show BitVec.ofNat 64 (8 * (0 : Fin 4).val) = 0#64 from rfl, BitVec.add_zero] using word 0
      have b : (storeWords copied (s.sp + 32#64) oneWords).read64 (s.sp + 8) = copied.read64 (s.sp + 8) := word 1
      have c : (storeWords copied (s.sp + 32#64) oneWords).read64 (s.sp + 16) = copied.read64 (s.sp + 16) := word 2
      have d : (storeWords copied (s.sp + 32#64) oneWords).read64 (s.sp + 24) = copied.read64 (s.sp + 24) := word 3
      unfold readWords
      rw [a, b, c, d]
    change (readWords (storeWords copied (s.sp + 32#64) oneWords) s.sp).bytes = _
    rw [intact]
    exact congrArg (·.bytes) (readStoredWords s.mem s.sp (readWords s.mem (s.readReg64 .x0)))


end Values

def saved (s : State) : State := runDecoded powerSave s
def seeded (s : State) : State := runDecoded powerSetup (saved s)

theorem save_write {base : Word} (c : Call base) (i : Fin 12) :
    c.cpu.mem.canWrite (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  have address : c.cpu.sp - 96#64 = (stackArea c.cpu).base + 160#64 := by
    change c.cpu.sp - 96#64 = c.cpu.sp - 256#64 + 160#64
    bv_omega
  rw [address, BitVec.add_assoc, ← BitVec.ofNat_add]
  apply caller_region_write _ _ c.stack_valid c.stackWrite
  have := i.isLt
  change 160 + 8 * i.val + 8 ≤ 256
  omega

theorem save_aligned {base : Word} (c : Call base) :
    (c.cpu.sp - 96#64) &&& 15#64 = 0#64 := by
  have h : c.cpu.sp &&& 15#64 = 0#64 := beq_iff_eq.mp c.stackAligned
  have fits : 256 ≤ c.cpu.sp.toNat := c.stackFits
  exact Crypto.Ed25519.PublicKey.ARM64.subAligned _ 96 (by omega) (by decide) h

private theorem saved_effect {base : Word} (c : Call base) :
    saved c.cpu = reserveLocals (enteredState c.cpu 96#64) 96#12 :=
  enter_caller c.cpu 96#12 c.stackAligned (save_aligned c) (save_write c)

theorem saved_control {base : Word} (c : Call base) :
    (saved c.cpu).sp = c.cpu.sp - 192#64 ∧
    (saved c.cpu).pc = base + 32#64 ∧
    (saved c.cpu).status = c.cpu.status := by
  rw [saved_effect c]
  change c.cpu.sp - 96#64 - 96#64 = _ ∧ c.cpu.pc + 28#64 + 4#64 = _ ∧ _
  rw [c.entry, BitVec.add_assoc]
  exact ⟨by bv_omega, rfl, rfl⟩

theorem outside_slice {base : Word} (c : Call base) (p : Word)
    (outside : ¬(stackArea c.cpu).Contains p) (off n : Nat) (fits : off + n ≤ 256) :
    n ≤ (p - ((stackArea c.cpu).base + BitVec.ofNat 64 off)).toNat := by
  by_contra h
  let i := (p - ((stackArea c.cpu).base + BitVec.ofNat 64 off)).toNat
  have small : i < n := by dsimp only [i]; omega
  have eq : p = (stackArea c.cpu).base + BitVec.ofNat 64 (off + i) := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    have cast : BitVec.ofNat 64 i = p - ((stackArea c.cpu).base + BitVec.ofNat 64 off) := by
      change BitVec.ofNat 64 (p - ((stackArea c.cpu).base + BitVec.ofNat 64 off)).toNat = _
      rw [BitVec.ofNat_toNat]
      simp
    rw [cast]
    bv_omega
  exact outside (eq ▸ caller_region_contains_offset _ c.stack_valid _ (by
    change off + i < 256
    omega))

private theorem saved_cells {base : Word} (c : Call base) (p : Word)
    (outside : ¬(stackArea c.cpu).Contains p) : (saved c.cpu).mem.cells p = c.cpu.mem.cells p := by
  rw [saved_effect c]
  change (Crypto.HMACSHA256.ARM64.frameMem c.cpu 96#64).cells p = _
  unfold Crypto.HMACSHA256.ARM64.frameMem
  apply writeWords_outside
  have address : c.cpu.sp - 96#64 = (stackArea c.cpu).base + 160#64 := by
    change c.cpu.sp - 96#64 = c.cpu.sp - 256#64 + 160#64
    bv_omega
  rw [address]
  exact outside_slice c p outside 160 96 (by decide)

structure EntryRun {base : Word} (c : Call base) : Prop where
  bounded : BoundedPath base c.cpu (seeded c.cpu) 18
  instruction : (seeded c.cpu).pc = base + 72#64
  cursor : (seeded c.cpu).readReg64 .x20 = 254#64
  table : (seeded c.cpu).readReg64 .x21 = c.cpu.readReg64 .x1
  target : (seeded c.cpu).readReg64 .x19 = c.cpu.readReg64 .x2
  stack : (seeded c.cpu).sp = c.cpu.sp - 192#64
  accumulator : accumulator (seeded c.cpu) = toLE 32 1
  data : input (seeded c.cpu) = fieldAt c.cpu (inputArea c.cpu).base
  outside : ∀ p, ¬(stackArea c.cpu).Contains p → (seeded c.cpu).mem.cells p = c.cpu.mem.cells p
  frame : ∀ j : Fin 96, let p := c.cpu.sp - 96#64 + BitVec.ofNat 64 j.val
    (seeded c.cpu).mem.cells p = (Crypto.HMACSHA256.ARM64.frameMem c.cpu 96#64).cells p

theorem EntryRun.path {base : Word} {c : Call base} (entry : EntryRun c) :
    Path base c.cpu (seeded c.cpu) := entry.bounded.path

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem enter_fresh {base : Word} (c : Call base) : EntryRun c := by
  obtain ⟨stack, site, status⟩ := saved_control c
  have live := status.trans c.running
  have pointer : (saved c.cpu).readReg64 .x0 = c.cpu.readReg64 .x0 :=
    (decoded_register_frame (· == 0) powerSave c.cpu (by decide +kernel)).regs 0 (by decide)
  have perms := seed_permissions powerSave c.cpu (by decide +kernel)
  have access : SeedAccess (saved c.cpu) := by
    refine ⟨?_, ?_, ?_⟩
    · change ((saved c.cpu).sp &&& 15#64 == 0#64) = true
      rw [stack]
      apply beq_iff_eq.mpr
      have h : c.cpu.sp &&& 15#64 = 0#64 := beq_iff_eq.mp c.stackAligned
      have fits : 256 ≤ c.cpu.sp.toNat := c.stackFits
      exact Crypto.Ed25519.PublicKey.ARM64.subAligned _ 192 (by omega) (by decide) h
    · intro i
      rw [pointer]
      have granted := caller_region_read _ _ c.inputValid c.inputRead (8 * i.val) 8 (by
        have := i.isLt
        change 8 * i.val + 8 ≤ 32
        omega)
      rw [saved_effect c]
      change (Crypto.HMACSHA256.ARM64.frameMem c.cpu 96#64).canRead _ 8 = true
      exact Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ _ _ _ granted
    · intro i
      have address : (saved c.cpu).sp = (stackArea c.cpu).base + 64#64 := by
        rw [stack]
        change c.cpu.sp - 192#64 = c.cpu.sp - 256#64 + 64#64
        bv_omega
      rw [address, BitVec.add_assoc, ← BitVec.ofNat_add]
      have granted := caller_region_write _ _ c.stack_valid c.stackWrite (64 + 8 * i.val) 8 (by
        have := i.isLt
        change 64 + 8 * i.val + 8 ≤ 256
        omega)
      simpa only [saved, Memory.canWrite, Memory.allPerm, perms] using granted
  obtain ⟨_, front⟩ := Crypto.Poly1305.ARM64.fragment_replay power_decodes.1
    (by simpa using c.entry) c.wrapper live
  have first : BoundedPath base c.cpu (saved c.cpu) 8 :=
    replay_bounded (routine := .wrapper) front (by decide +kernel)
  have setup := setup_control (saved c.cpu) access
  have suffixLive := setup.1.trans live
  obtain ⟨_, suffix⟩ := Crypto.Poly1305.ARM64.fragment_replay power_decodes.2.1
    site (first.path.code c.wrapper) suffixLive
  have last : BoundedPath base (saved c.cpu) (seeded c.cpu) 10 :=
    replay_bounded (routine := .wrapper) suffix (by decide +kernel)
  have placed := setup_memory (saved c.cpu) access
  have init := setup_value (saved c.cpu) access
  refine ⟨first.trans last, ?_, setup.2.2.1, ?_, ?_, placed.1.trans stack, init.1, ?_, ?_, ?_⟩
  · change (runDecoded powerSetup (saved c.cpu)).pc = _
    rw [setup.2.1, site, BitVec.add_assoc]
    rfl
  · exact setup.2.2.2.1.trans
      ((decoded_register_frame (· == 1) powerSave c.cpu (by decide +kernel)).regs 1 (by decide))
  · exact setup.2.2.2.2.trans
      ((decoded_register_frame (· == 2) powerSave c.cpu (by decide +kernel)).regs 2 (by decide))

  · refine init.2.trans ?_
    rw [pointer]
    apply field_eq_of_cells
    intro j
    have inside := caller_region_contains_offset _ c.inputValid j.val j.isLt
    apply saved_cells
    exact fun hit => c.stackInput _ ⟨hit, inside⟩
  · intro p apart
    have address : (saved c.cpu).sp = (stackArea c.cpu).base + 64#64 := by
      rw [stack]
      change c.cpu.sp - 192#64 = c.cpu.sp - 256#64 + 64#64
      bv_omega
    change (runDecoded powerSetup (saved c.cpu)).mem.cells p = _
    rw [placed.2]
    have storeBase : 32 ≤ (p - (saved c.cpu).sp).toNat := by
      rw [address]
      exact outside_slice c p apart 64 32 (by decide)
    have storeAcc : 32 ≤ (p - ((saved c.cpu).sp + 32#64)).toNat := by
      rw [address, BitVec.add_assoc, show 64#64 + 32#64 = (96#64 : Word) from rfl]
      exact outside_slice c p apart 96 32 (by decide)
    exact (storeWords_outside _ _ _ _ storeAcc).trans
      ((storeWords_outside _ _ _ _ storeBase).trans (saved_cells c p apart))

  · intro j
    have head : c.cpu.sp - 96#64 = (saved c.cpu).sp + 96#64 := by rw [stack]; bv_omega
    let p := c.cpu.sp - 96#64 + BitVec.ofNat 64 j.val
    have offsets : ∀ k : Fin 96, 32 ≤ (96#64 + BitVec.ofNat 64 k.val).toNat ∧
        32 ≤ (64#64 + BitVec.ofNat 64 k.val).toNat := by decide +kernel
    have offBase : 32 ≤ (p - (saved c.cpu).sp).toNat := by
      unfold p
      rw [head]
      have delta (x o : Word) : x + 96#64 + o - x = 96#64 + o := by bv_omega
      rw [delta]
      exact (offsets j).1
    have offAcc : 32 ≤ (p - ((saved c.cpu).sp + 32#64)).toNat := by
      unfold p
      rw [head]
      have delta (x o : Word) : x + 96#64 + o - (x + 32#64) = 64#64 + o := by bv_omega
      rw [delta]
      exact (offsets j).2
    change (runDecoded powerSetup (saved c.cpu)).mem.cells p = _
    rw [placed.2, storeWords_outside _ _ _ _ offAcc, storeWords_outside _ _ _ _ offBase, saved_effect c]
    rfl

end Crypto.Ed25519.FePow.ARM64
