import Proofs.BlsFpPow.ARMAccumulator

namespace Crypto.BlsFpPow.ARM64

open Arm64
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)

private structure Jumped (s t : State) : Prop where
  pc : t.pc = s.pc + 184#64
  live : t.status = s.status
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  register : ∀ r, t.readReg64 r = s.readReg64 r

private theorem zero_branch (s : State) : Jumped s (execute zeroJump s) :=
  ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

theorem zero_copy_access {base : Word} (c : Invocation base) {s : State} (start : Scanned c s)
    (pc : s.pc = base + 184#64) :
    let ready := runDecoded (pointAtOne 184 0) s
    CopyPointers s ready (oneArea base).base s.sp 12#64 ∧
      CopyAccess ready (slot c.cpu 0).base (oneArea base).base := by
  have native := one_pointers_full s base 184 0 pc (by decide)
  have ptr : CopyPointers s (runDecoded (pointAtOne 184 0) s) (oneArea base).base s.sp 12#64 := by
    simpa using native
  have w := start.frame.working.move ptr.memory ptr.stack
  have apart : (fullStack c.cpu).Disjoint (oneArea base) := fun p h =>
    c.constantsDisjoint p (.inr h.1) (.inl h.2)
  exact ⟨ptr, CopyAccess.stack_from_external c w 0 (oneArea base).base c.validOne apart c.oneRead⟩

def zeroState (s : State) : State := execute zeroJump (runDecoded copy48 (runDecoded (pointAtOne 184 0) s))

set_option maxRecDepth 15000 in
private theorem zero_result {base : Word} (c : Invocation base) {s ready copied out : State}
    (start : Scanned c s) (w : WorkingMemory c ready) (mem : ready.mem = s.mem)
    (active : out.status = .Running) (branch : Jumped copied out)
    (dest : ready.readReg64 .x19 = s.readReg64 .x19) (exp : ready.readReg64 .x20 = s.readReg64 .x20)
    (result : CopyResult ready copied (slot c.cpu 0).base (oneArea base).base)
    (data : readWords ready.mem (oneArea base).base = readWords c.cpu.mem (oneArea base).base)
    {events : List InstructionObservation} (walk : LinkedExecution (imageAt base) s events out) : Accumulator c out 0 := by
  have saved := ((start.frame.saved.same mem).copy 0 result).same branch.memory
  refine ⟨⟨?_, saved, active, (branch.register .x19).trans (result.destination.trans (dest.trans start.frame.destination)),
    (branch.register .x20).trans (result.exponent.trans (exp.trans start.frame.exponent))⟩, ?_, ?_⟩
  · refine ⟨branch.stack.trans (result.stack.trans w.stack), ?_, ?_, ?_⟩
    · intro p outside
      rw [branch.memory]
      exact result.keeps_external c w 0 p outside
    · intro a num h
      exact linked_keeps_read walk a num (start.frame.working.readable a num h)
    · intro a num
      exact (linked_keeps_write walk a num).trans (start.frame.working.writable a num)
  · intro j
    rw [branch.memory, result.slot_kept c 0 (tableSlot j) (accumulator_apart c j), mem]
    exact start.entries j
  · rw [branch.memory, result.words, data, tableValue, power_zero, encoded_one]
    exact c.oneMatch

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6500000 in
theorem zero_accumulator_exact {base : Word} (c : Invocation base) {s : State} (start : Scanned c s)
    (pc : s.pc = base + 184#64) (image : (imageAt base .wrapper).CodeLoaded s.mem) :
    ∃ events, LinkedExecution (imageAt base) s events (zeroState s) ∧
      Accumulator c (zeroState s) 0 ∧ (zeroState s).pc = base + 404#64 := by
  let ready := runDecoded (pointAtOne 184 0) s
  let copied := runDecoded copy48 ready
  let out := execute zeroJump copied
  obtain ⟨ptr, access⟩ := zero_copy_access c start pc
  have regs := one_pointer_frame s 184 0
  have readyLive : ready.status = .Running := ptr.status.trans start.frame.active
  have readyPC : ready.pc = base + BitVec.ofNat 64 196 := by
    change (runDecoded (pointAtOne 184 0) s).pc = _
    rw [ptr.pc, pc, BitVec.add_assoc]
    rfl
  have setupBytes : Checked 184 (pointAtOne 184 0) := by decide +kernel
  obtain ⟨_, _, setup⟩ := wrapper_fragment setupBytes pc image readyLive
  have w := start.frame.working.move ptr.memory ptr.stack
  have apart : (fullStack c.cpu).Disjoint (oneArea base) := fun p h =>
    c.constantsDisjoint p (.inr h.1) (.inl h.2)
  have dst : pairTarget ready = (slot c.cpu 0).base := by
    change pairTarget (runDecoded (pointAtOne 184 0) s) = _
    rw [ptr.target, slot_zero]
    exact start.frame.working.stack
  obtain ⟨_, copiedPath, result⟩ := CopySite.emptyPower.execute readyPC readyLive (setup.keeps_code image)
    access dst ptr.source
  have prefixPath := setup.append copiedPath
  have beforeJump : copied.pc = base + 220#64 := by
    change (runDecoded copy48 ready).pc = _
    rw [result.pc, readyPC, BitVec.add_assoc]
    rfl
  have jumpBytes : Checked 220 [zeroJump] := by decide +kernel
  have copAlive : copied.status = .Running := result.live.trans readyLive
  have branch := zero_branch copied
  have stillLive : out.status = .Running := branch.live.trans copAlive
  obtain ⟨_, _, jump⟩ := wrapper_fragment jumpBytes beforeJump (prefixPath.keeps_code image) stillLive
  have linked := prefixPath.append jump
  have data : readWords ready.mem (oneArea base).base = readWords c.cpu.mem (oneArea base).base :=
    w.unmodified_source c _ c.validOne (by change 48 ≤ 48; decide) apart
  refine ⟨_, linked, zero_result c start w ptr.memory stillLive branch (regs.regs 19#5 (by decide))
    (regs.regs 20#5 (by decide)) result data linked, ?_⟩
  change (execute zeroJump copied).pc = _
  rw [branch.pc, beforeJump, BitVec.add_assoc]
  rfl

theorem zero_accumulator {base : Word} (c : Invocation base) {s : State} (start : Scanned c s)
    (pc : s.pc = base + 184#64) (image : (imageAt base .wrapper).CodeLoaded s.mem) :
    ∃ out events, LinkedExecution (imageAt base) s events out ∧ Accumulator c out 0 ∧ out.pc = base + 404#64 :=
  ⟨zeroState s, zero_accumulator_exact c start pc image⟩

end Crypto.BlsFpPow.ARM64
