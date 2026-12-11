import Proofs.Ed25519FePow.ARM64LinkedRound
import Proofs.Ed25519PublicKey.ARM64AddressGeometry

namespace Crypto.Ed25519.FePow.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded caller_region_read caller_region_write)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)
open Crypto.Poly1305.ARM64 (enter_caller run_append reserveLocals)
open Crypto.HMACSHA256.ARM64 (enteredState)

private structure SeedAccess (s : State) : Prop where
  aligned : s.spAligned = true
  read : ∀ i : Fin 4, s.mem.canRead (s.readReg64 .x0 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  write : ∀ i : Fin 8, s.mem.canWrite (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true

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
    out.status = s.status ∧ out.pc = s.pc + 16#64 ∧ out.sp = s.sp := by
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
  simp (config := {decide := true}) [seedInput, runDecoded, execInstWithSvc, execLdp, execStp,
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
  rw [show (runDecoded seedInput s).sp = s.sp from (input_control s access).2.2]
  simpa only [Memory.canWrite, Memory.allPerm, seed_permissions seedInput s (by decide +kernel)] using access.write i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem accumulator_control (s : State) (aligned : s.spAligned = true)
    (w0 : s.mem.canWrite (s.sp + 32#64) 8 = true) (w1 : s.mem.canWrite (s.sp + 40#64) 8 = true)
    (w2 : s.mem.canWrite (s.sp + 48#64) 8 = true) (w3 : s.mem.canWrite (s.sp + 56#64) 8 = true) :
    let out := runDecoded seedAccumulator s
    out.status = s.status ∧ out.pc = s.pc + 12#64 := by
  unfold State.spAligned at aligned
  simp (config := {decide := true}) [seedAccumulator, runDecoded, execInstWithSvc, execMoveWide,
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
    rw [show copied.sp = moved.sp from input.2.2]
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
  rw [show acc.pc = _ from seeded.2, show copied.pc = _ from input.2.1,
    show moved.pc = _ from pointers_pc s, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
  rfl

def saved (s : State) : State := runDecoded powerSave s
def seeded (s : State) : State := runDecoded powerSetup (saved s)

private theorem saved_effect {base : Word} (c : Call base) :
    saved c.cpu = reserveLocals (enteredState c.cpu 96#64) 96#12 := by
  have w (i : Fin 12) : c.cpu.mem.canWrite (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    have address : c.cpu.sp - 96#64 = (stackArea c.cpu).base + 160#64 := by
      change c.cpu.sp - 96#64 = c.cpu.sp - 256#64 + 160#64
      bv_omega
    rw [address, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply caller_region_write _ _ c.stack_valid c.stackWrite
    have := i.isLt
    change 160 + 8 * i.val + 8 ≤ 256
    omega
  have aligned : (c.cpu.sp - 96#64) &&& 15#64 = 0#64 := by
    have h : c.cpu.sp &&& 15#64 = 0#64 := beq_iff_eq.mp c.stackAligned
    have fits : 256 ≤ c.cpu.sp.toNat := c.stackFits
    exact Crypto.Ed25519.PublicKey.ARM64.subAligned _ 96 (by omega) (by decide) h
  exact enter_caller c.cpu 96#12 c.stackAligned aligned w

private theorem saved_control {base : Word} (c : Call base) :
    (saved c.cpu).sp = c.cpu.sp - 192#64 ∧
    (saved c.cpu).pc = base + 32#64 ∧
    (saved c.cpu).status = c.cpu.status := by
  rw [saved_effect c]
  change c.cpu.sp - 96#64 - 96#64 = _ ∧ c.cpu.pc + 28#64 + 4#64 = _ ∧ _
  rw [c.entry, BitVec.add_assoc]
  exact ⟨by bv_omega, rfl, rfl⟩

structure EntryRun {base : Word} (c : Call base) : Prop where
  path : Path base c.cpu (seeded c.cpu)
  instruction : (seeded c.cpu).pc = base + 72#64
  cursor : (seeded c.cpu).readReg64 .x20 = 254#64
  table : (seeded c.cpu).readReg64 .x21 = c.cpu.readReg64 .x1
  target : (seeded c.cpu).readReg64 .x19 = c.cpu.readReg64 .x2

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
  have first : Path base c.cpu (saved c.cpu) := ⟨_,
    Crypto.ARM64.Linked.replay_linked (imageAt := imageAt base) (routine := Routine.wrapper) front
      (by decide +kernel)⟩
  have setup := setup_control (saved c.cpu) access
  have suffixLive := setup.1.trans live
  obtain ⟨_, suffix⟩ := Crypto.Poly1305.ARM64.fragment_replay power_decodes.2.1
    site (first.code c.wrapper) suffixLive
  have last : Path base (saved c.cpu) (seeded c.cpu) := ⟨_,
    Crypto.ARM64.Linked.replay_linked (imageAt := imageAt base) (routine := Routine.wrapper) suffix
      (by decide +kernel)⟩
  refine ⟨first.trans last, ?_, setup.2.2.1, ?_, ?_⟩
  · change (runDecoded powerSetup (saved c.cpu)).pc = _
    rw [setup.2.1, site, BitVec.add_assoc]
    rfl
  · exact setup.2.2.2.1.trans
      ((decoded_register_frame (· == 1) powerSave c.cpu (by decide +kernel)).regs 1 (by decide))
  · exact setup.2.2.2.2.trans
      ((decoded_register_frame (· == 2) powerSave c.cpu (by decide +kernel)).regs 2 (by decide))

end Crypto.Ed25519.FePow.ARM64
