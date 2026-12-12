import Proofs.KzgRootsOfUnity.Qualified.ARMResources

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.Kzg.RootsOfUnity.Qualified.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine checkStraightLine_permitted)
open Crypto.X25519.Mul.ARM64 (movz)

def withGenerator (s : State) : State :=
  let updated := (s.setMem (s.mem.write64 (s.sp + 64#64) 7#64)).writeReg64 .x9 7#64
  ((updated.writeReg64 .x0 (s.sp + 64#64)).writeReg64 .x1 (s.readReg64 .x19)).setPC (s.pc + 16#64)

theorem generator_effect (s : State) (aligned : s.spAligned = true)
    (write : s.mem.canWrite (s.sp + 64#64) 8 = true) :
    runDecoded prepareGenerator s = withGenerator s := by
  change (s.sp &&& 15#64 == 0#64) = true at aligned
  have alignedMask : s.sp &&& 15#64 = 0#64 := beq_iff_eq.mp aligned
  simp (config := {decide := true}) [prepareGenerator, withGenerator, runDecoded, movz, execInstWithSvc,
    execMoveWide, execStr, evalAddrMode, AddrMode.baseReg, checkAddrSPAligned, checkRegSPAligned,
    Memory.writeSized, MemWidth.bytes, execAddSubImm, evalAddSub, addWithCarry64_add, State.spAligned, alignedMask, write,
    State.readReg64, State.writeReg64, State.readReg, State.writeReg, State.setPC, State.advancePC,
    State.setMem, RegFile.read, RegFile.write, Reg.x0, Reg.x1, Reg.x9, Reg.x19, BitVec.add_assoc]

theorem generator_fields (s : State) :
    (withGenerator s).sp = s.sp ∧ (withGenerator s).pc = s.pc + 16#64 ∧
    (withGenerator s).readReg64 .x0 = s.sp + 64#64 ∧
    (withGenerator s).readReg64 .x1 = s.readReg64 .x19 ∧
    (withGenerator s).readReg64 .x19 = s.readReg64 .x19 ∧
    (withGenerator s).readReg64 .x20 = s.readReg64 .x20 ∧
    (withGenerator s).status = s.status := by
  simp (config := {decide := true}) [withGenerator, State.readReg64, State.writeReg64, State.readReg,
    State.writeReg, State.setPC, State.setMem, RegFile.read, RegFile.write]

def generatorEvents (base sp : Word) : List InstructionObservation :=
  [⟨base + 0x74#64, base + 0x78#64, sp, sp, []⟩,
   ⟨base + 0x78#64, base + 0x7c#64, sp, sp, [⟨true, sp + 64#64, 8⟩]⟩,
   ⟨base + 0x7c#64, base + 0x80#64, sp, sp, []⟩,
   ⟨base + 0x80#64, base + 0x84#64, sp, sp, []⟩]

theorem generator_events {base : Word} {s : State} (pc : s.pc = base + 0x74#64)
    (aligned : s.spAligned = true) (write : s.mem.canWrite (s.sp + 64#64) 8 = true) :
    decodedEvents prepareGenerator s = generatorEvents base s.sp := by
  have alignedMask : (s.sp &&& 15#64) == 0#64 := aligned
  simp (config := {decide := true}) [prepareGenerator, generatorEvents, decodedEvents, instructionObservation,
    dataAccesses, movz, execInstWithSvc, execMoveWide, execStr, evalAddrMode, AddrMode.baseReg,
    checkAddrSPAligned, checkRegSPAligned, Memory.writeSized, MemWidth.bytes, execAddSubImm,
    evalAddSub, addWithCarry64_add, State.spAligned, alignedMask, write, State.readReg64, State.writeReg64,
    State.readReg, State.writeReg, State.setPC, State.advancePC, State.setMem, RegFile.read, RegFile.write,
    Reg.x0, Reg.x1, Reg.x9, Reg.x19, BitVec.add_assoc, pc]
  all_goals rfl

theorem generator_path {base : Word} {s : State} (pc : s.pc = base + 0x74#64)
    (loaded : (imageAt base .roots).CodeLoaded s.mem) (live : s.status = .Running)
    (aligned : s.spAligned = true) (write : s.mem.canWrite (s.sp + 64#64) 8 = true) :
    LinkedExecution (imageAt base) s (decodedEvents prepareGenerator s) (withGenerator s) := by
  have checked : checkStraightLine image 0x74 prepareGenerator = true := by decide +kernel
  have exactState := generator_effect s aligned write
  have awake : (runDecoded prepareGenerator s).status = .Running := by
    rw [exactState]
    exact live
  obtain ⟨trace, path⟩ := fragment_replay checked pc loaded awake
  rw [path.decoded_events, exactState] at path
  exact replay_linked (routine := Code.roots) path (checkStraightLine_permitted checked)

def withPower (s : State) : State :=
  (((s.writeReg64 .x0 (s.readReg64 .x19)).writeReg64 .x1 s.sp).writeReg64 .x2
    (s.sp + 32#64)).setPC (s.pc + 12#64)

theorem power_effect (s : State) : runDecoded preparePower s = withPower s := by
  simp (config := {decide := true}) [preparePower, withPower, runDecoded, execInstWithSvc,
    execAddSubImm, evalAddSub, addWithCarry64_add, State.readReg64, State.writeReg64, State.readReg,
    State.writeReg, State.setPC, State.advancePC, RegFile.read, RegFile.write, BitVec.add_assoc]

theorem power_fields (s : State) :
    (withPower s).sp = s.sp ∧ (withPower s).pc = s.pc + 12#64 ∧
    (withPower s).readReg64 .x0 = s.readReg64 .x19 ∧
    (withPower s).readReg64 .x1 = s.sp ∧
    (withPower s).readReg64 .x2 = s.sp + 32#64 ∧
    (withPower s).readReg64 .x19 = s.readReg64 .x19 ∧
    (withPower s).readReg64 .x20 = s.readReg64 .x20 ∧
    (withPower s).mem = s.mem ∧ (withPower s).status = s.status := by
  simp (config := {decide := true}) [withPower, State.readReg64, State.writeReg64, State.readReg,
    State.writeReg, State.setPC, RegFile.read, RegFile.write]

def powerEvents (base sp : Word) : List InstructionObservation :=
  [⟨base + 0x88#64, base + 0x8c#64, sp, sp, []⟩,
   ⟨base + 0x8c#64, base + 0x90#64, sp, sp, []⟩,
   ⟨base + 0x90#64, base + 0x94#64, sp, sp, []⟩]

theorem power_events {base : Word} {s : State} (pc : s.pc = base + 0x88#64) :
    decodedEvents preparePower s = powerEvents base s.sp := by
  change [InstructionObservation.mk s.pc (s.pc + 4#64) s.sp s.sp [],
      InstructionObservation.mk (s.pc + 4#64) (s.pc + 4#64 + 4#64) s.sp s.sp [],
      InstructionObservation.mk (s.pc + 4#64 + 4#64) (s.pc + 4#64 + 4#64 + 4#64) s.sp s.sp []] = _
  simp only [pc, BitVec.add_assoc]
  rfl

def Callee.event (c : Callee) (base sp : Word) : InstructionObservation :=
  ⟨base + BitVec.ofNat 64 c.offset, c.destination base, sp, sp, []⟩

theorem Callee.observation (c : Callee) {base : Word} {s : State}
    (pc : s.pc = base + BitVec.ofNat 64 c.offset) :
    instructionObservation c.branch s = c.event base s.sp := by
  have result := c.enters pc
  have accesses : dataAccesses c.branch s = [] := by cases c <;> rfl
  change InstructionObservation.mk s.pc (c.enter s).pc s.sp (c.enter s).sp (dataAccesses c.branch s) = _
  rw [accesses, result.1, result.2.2.1, pc]
  rfl

theorem power_path {base : Word} {s : State} (pc : s.pc = base + 0x88#64)
    (loaded : (imageAt base .roots).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (imageAt base) s (decodedEvents preparePower s) (withPower s) := by
  have checked : checkStraightLine image 0x88 preparePower = true := by decide +kernel
  have exactState := power_effect s
  have awake : (runDecoded preparePower s).status = .Running := by rw [exactState]; exact live
  obtain ⟨trace, path⟩ := fragment_replay checked pc loaded awake
  rw [path.decoded_events, exactState] at path
  exact replay_linked (routine := Code.roots) path (checkStraightLine_permitted checked)

end Crypto.Kzg.RootsOfUnity.Qualified.ARM64
