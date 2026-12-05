import Proofs.BlsFpPow.ARMSaved

namespace Crypto.BlsFpPow.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpMul.ARM64 (tableInput)
open Crypto.HMACSHA256.ARM64 (frameMem)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.BlsFp12Conjugate.ARM64 (pairTarget pairSource)

structure SeedFrame {base : Word} (c : Invocation base) (s : State) : Prop where
  working : WorkingMemory c s
  saved : SavedIntact c s
  active : s.status = .Running
  destination : s.readReg64 .x19 = (outputArea c.cpu).base
  exponent : s.readReg64 .x20 = (exponentArea c.cpu).base

structure OneSeed {base : Word} (c : Invocation base) (s : State) : Prop where
  frame : SeedFrame c s
  pc : s.pc = base + 76#64
  input : s.readReg64 .x1 = (inputArea c.cpu).base
  one : (tableInput s.mem (slot c.cpu 1).base).value = montgomeryOne

def oneSeedAfter (s : State) : State := runDecoded copy48 (runDecoded (pointAtOne 40 48) s)
def oneSeedState (s : State) : State := oneSeedAfter (captured s)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6500000 in
private theorem seed_one_after_capture {base : Word} (c : Invocation base) (captured : State)
    (captures : Captured c.cpu captured) (working : WorkingMemory c captured) (savedBefore : SavedIntact c captured)
    {initial : List InstructionObservation} (before : LinkedExecution (imageAt base) c.cpu initial captured) :
    ∃ events, LinkedExecution (imageAt base) c.cpu events (oneSeedAfter captured) ∧ OneSeed c (oneSeedAfter captured) := by
  let ready := runDecoded (pointAtOne 40 48) captured
  let out := runDecoded copy48 ready
  have capturePC : captured.pc = base + BitVec.ofNat 64 40 := captures.pc.trans (congrArg (· + 40#64) c.pc)
  have pointers := one_pointers_full captured base 40 48 capturePC (by decide)
  have fields := one_pointer_frame captured 40 48
  have liveReady : ready.status = .Running := pointers.status.trans (captures.status.trans c.live)
  have readyPC : ready.pc = base + BitVec.ofNat 64 52 := by
    rw [pointers.pc, capturePC, BitVec.add_assoc]
    rfl
  have code : Checked 40 (pointAtOne 40 48) := by decide +kernel
  obtain ⟨_, _, setup⟩ := wrapper_fragment code capturePC (before.keeps_code c.wrapperLoaded) liveReady
  have start := before.append setup
  have writable := working.move pointers.memory pointers.stack
  have separate : (fullStack c.cpu).Disjoint (oneArea base) := fun p both =>
    c.constantsDisjoint p (.inr both.1) (.inl both.2)
  have access := CopyAccess.stack_from_external c writable 1 (oneArea base).base c.validOne separate c.oneRead
  have target : pairTarget ready = (slot c.cpu 1).base := by
    rw [pointers.target, working.stack, slot_base]
    rfl
  obtain ⟨_, path, copy⟩ := CopySite.tableOne.execute readyPC liveReady (start.keeps_code c.wrapperLoaded)
    access target pointers.source
  have linked := start.append path
  have outStack : out.sp = localBase c.cpu := copy.stack.trans writable.stack
  have workingOut := WorkingMemory.of_path c linked outStack (copy.keeps_external c writable 1)
  have saved : SavedIntact c out := (savedBefore.same pointers.memory).copy 1 copy
  have constant : readWords ready.mem (oneArea base).base = readWords c.cpu.mem (oneArea base).base :=
    writable.unmodified_source c _ c.validOne (by change 48 ≤ 48; decide) separate
  refine ⟨_, linked, ⟨⟨workingOut, saved, copy.live.trans liveReady,
    copy.destination.trans ((fields.regs 19#5 (by decide)).trans captures.destination),
    copy.exponent.trans ((fields.regs 20#5 (by decide)).trans captures.exponent)⟩, ?_, ?_, ?_⟩⟩
  · change (runDecoded copy48 ready).pc = _
    rw [copy.pc, readyPC, BitVec.add_assoc]
    rfl
  · exact copy.initialBase.trans ((fields.regs 1#5 (by decide)).trans captures.input)
  · change (readWords out.mem (slot c.cpu 1).base).value = _
    rw [copy.words, constant]
    exact c.oneMatch

theorem seed_one_exact {base : Word} (c : Invocation base) :
    ∃ events, LinkedExecution (imageAt base) c.cpu events (oneSeedState c.cpu) ∧ OneSeed c (oneSeedState c.cpu) := by
  obtain ⟨_, initial, working⟩ := c.enter
  exact seed_one_after_capture c (captured c.cpu) (captured_fields c.cpu) working (SavedIntact.capture c) initial

theorem seed_one {base : Word} (c : Invocation base) :
    ∃ out events, LinkedExecution (imageAt base) c.cpu events out ∧ OneSeed c out :=
  ⟨oneSeedState c.cpu, seed_one_exact c⟩

structure TableSeeds {base : Word} (c : Invocation base) (s : State) : Prop where
  frame : SeedFrame c s
  pc : s.pc = base + 108#64
  one : (tableInput s.mem (slot c.cpu 1).base).value = montgomeryOne
  input : tableInput s.mem (slot c.cpu 2).base = tableInput c.cpu.mem (inputArea c.cpu).base

def baseSeedAfter (s : State) : State := runDecoded copy48 (runDecoded pointAtBase s)
def tableSeedsState (s : State) : State := baseSeedAfter (oneSeedState s)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 7000000 in
private theorem seed_table_after_one {base : Word} (c : Invocation base) (s : State)
    (first : OneSeed c s) {events : List InstructionObservation}
    (firstPath : LinkedExecution (imageAt base) c.cpu events s) :
    ∃ events, LinkedExecution (imageAt base) c.cpu events (baseSeedAfter s) ∧ TableSeeds c (baseSeedAfter s) := by
  let ready := runDecoded pointAtBase s
  let out := runDecoded copy48 ready
  have pointers := base_pointers s
  have regs := base_pointer_frame s
  have liveReady : ready.status = .Running := pointers.status.trans first.frame.active
  have readyPC : ready.pc = base + BitVec.ofNat 64 84 := by
    change (runDecoded pointAtBase s).pc = _
    rw [pointers.pc, first.pc, BitVec.add_assoc]
    rfl
  have setupBytes : Checked 76 pointAtBase := by decide +kernel
  obtain ⟨_, _, setup⟩ := wrapper_fragment setupBytes first.pc (firstPath.keeps_code c.wrapperLoaded) liveReady
  have start := firstPath.append setup
  have working := first.frame.working.move pointers.memory pointers.stack
  have access := CopyAccess.stack_from_external c working 2 (inputArea c.cpu).base c.validInput c.stackInput c.inputRead
  have target : pairTarget ready = (slot c.cpu 2).base := by
    rw [pointers.target, first.frame.working.stack, slot_base]
    rfl
  have source : pairSource ready = (inputArea c.cpu).base := pointers.source.trans first.input
  obtain ⟨_, path, copy⟩ := CopySite.tableBase.execute readyPC liveReady (start.keeps_code c.wrapperLoaded)
    access target source
  have linked := start.append path
  have outStack : out.sp = localBase c.cpu := copy.stack.trans working.stack
  have workingOut := WorkingMemory.of_path c linked outStack (copy.keeps_external c working 2)
  have saved : SavedIntact c out := (first.frame.saved.same pointers.memory).copy 2 copy
  refine ⟨_, linked, ⟨⟨workingOut, saved, copy.live.trans liveReady,
    copy.destination.trans ((regs.regs 19#5 (by decide)).trans first.frame.destination),
    copy.exponent.trans ((regs.regs 20#5 (by decide)).trans first.frame.exponent)⟩, ?_, ?_, ?_⟩⟩
  · change (runDecoded copy48 ready).pc = _
    rw [copy.pc, readyPC, BitVec.add_assoc]
    rfl
  · have apart : (slot c.cpu 2).Disjoint (slot c.cpu 1) := fun p h =>
      slot_separated c (i := 1) (j := 2) (by decide) p ⟨h.2, h.1⟩
    change (readWords out.mem (slot c.cpu 1).base).value = _
    rw [copy.slot_kept c 2 1 apart, pointers.memory]
    exact first.one
  · change readWords out.mem _ = readWords c.cpu.mem _
    rw [copy.words]
    exact working.unmodified_source c _ c.validInput (by change 48 ≤ 48; decide) c.stackInput

theorem seed_table_exact {base : Word} (c : Invocation base) :
    ∃ events, LinkedExecution (imageAt base) c.cpu events (tableSeedsState c.cpu) ∧ TableSeeds c (tableSeedsState c.cpu) := by
  obtain ⟨_, firstPath, first⟩ := seed_one_exact c
  exact seed_table_after_one c (oneSeedState c.cpu) first firstPath

theorem seed_table {base : Word} (c : Invocation base) :
    ∃ out events, LinkedExecution (imageAt base) c.cpu events out ∧ TableSeeds c out :=
  ⟨tableSeedsState c.cpu, seed_table_exact c⟩

end Crypto.BlsFpPow.ARM64
