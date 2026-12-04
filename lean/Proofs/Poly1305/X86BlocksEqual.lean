import Proofs.Poly1305.X86BlocksTrace
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Poly1305.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority savedBase)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.X86_64 (byteView Event ReportedAccess savedReg)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Keccak256 (byteLength)

def blocksStateRegion (s : Cpu) : Region := ⟨s.regs.get .rdi, 64⟩
def blocksAccumulatorRegion (s : Cpu) : Region := ⟨s.regs.get .rdi, 24⟩
def blocksDataRegion (s : Cpu) : Region := ⟨s.regs.get .rsi, inputCount s⟩
def blocksStackRegion (s : Cpu) : Region := ⟨stackFloor s, 72⟩
def blocksFrameRegion (s : Cpu) : Region := ⟨stackFloor s, 80⟩
def blocksLinkRegion (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def blocksCodeRegion (base : Word) : Region := ⟨base, byteLength blocksInstructions⟩

def blocksScope (base : Word) (s : Cpu) : BorrowScope where
  shared p := (blocksDataRegion s).Contains p ∨ (blocksLinkRegion s).Contains p ∨ (blocksCodeRegion base).Contains p
  exclusive p := (blocksStateRegion s).Contains p ∨ (blocksStackRegion s).Contains p

structure BlocksInvocation (base : Word) where
  cpu : Cpu
  pc : cpu.rip = base
  image : loaded blocksInstructions base cpu
  live : cpu.ms = none
  returnCanonical : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  stateAligned : (blocksStateRegion cpu).base.toNat % 8 = 0
  dataAligned : (blocksDataRegion cpu).base.toNat % 8 = 0
  stateExtent : (blocksStateRegion cpu).Valid
  dataExtent : (blocksDataRegion cpu).Valid
  stackExtent : (blocksStackRegion cpu).Valid
  frameExtent : (blocksFrameRegion cpu).Valid
  codeExtent : (blocksCodeRegion base).Valid
  stateData : (blocksStateRegion cpu).Disjoint (blocksDataRegion cpu)
  stateStack : (blocksStateRegion cpu).Disjoint (blocksFrameRegion cpu)
  stateCode : (blocksStateRegion cpu).Disjoint (blocksCodeRegion base)
  stackData : (blocksStackRegion cpu).Disjoint (blocksDataRegion cpu)
  stackCode : (blocksStackRegion cpu).Disjoint (blocksCodeRegion base)
  authority : Authority
  code : BlocksCode base authority
  grants : BlocksAuthority authority cpu
  scopeRights : ScopedAuthority (blocksScope base cpu) authority
  pad : Bool
  padBit : cpu.regs.get .rcx = BitVec.ofNat 64 pad.toNat
  reduced : stateAccumulator (byteView cpu.mem) (blocksStateRegion cpu).base < 4 * radix ^ 2 + radix
  lowKey : limb cpu 3 = clampLow (limb cpu 3)
  highKey : limb cpu 4 = clampHigh (limb cpu 4)
  keyScale : (limb cpu 5).toNat = (limb cpu 4).toNat + (limb cpu 4).toNat / 4

def BlocksInvocation.Environment {base : Word} (call : BlocksInvocation base) :=
  Crypto.X86_64.Environment (blocksScope base call.cpu)

private theorem BlocksInvocation.accExtent {base : Word} (call : BlocksInvocation base) :
    (blocksAccumulatorRegion call.cpu).Valid := by
  have state := call.stateExtent
  change (call.cpu.regs.get .rdi).toNat + 64 ≤ 2 ^ 64 at state
  change (call.cpu.regs.get .rdi).toNat + 24 ≤ 2 ^ 64
  omega

private theorem BlocksInvocation.entry {base : Word} (call : BlocksInvocation base) : BlocksEntry call.cpu call.pad := by
  refine ⟨call.live, ?_, call.returnCanonical, ?_, ?_, ?_, call.padBit, call.reduced, ?_, ?_, ?_, call.keyScale⟩
  · intro i hi
    rw [call.pc]
    exact (call.code.code i (by simpa [show byteLength blocksInstructions = blocksSize by decide +kernel] using hi)).1
  · intro i hi
    apply caller_outside_delta (blocksStackRegion call.cpu) call.stackExtent
    intro onStack
    have state := caller_region_contains_offset _ call.stateExtent i hi
    have inFrame : (blocksFrameRegion call.cpu).Contains (call.cpu.regs.get .rdi + BitVec.ofNat 64 i) := by
      simp only [Region.Contains, blocksStackRegion] at onStack
      simp only [Region.Contains, blocksFrameRegion]
      exact ⟨onStack.1, by omega⟩
    exact call.stateStack _ ⟨state, inFrame⟩
  · intro i hi
    apply caller_outside_delta (blocksStackRegion call.cpu) call.stackExtent
    intro onStack
    exact call.stackData _ ⟨onStack, caller_region_contains_offset _ call.dataExtent i hi⟩
  · intro i hi
    apply caller_outside_delta (blocksAccumulatorRegion call.cpu) call.accExtent
    intro inside
    have inState : (blocksStateRegion call.cpu).Contains (savedBase call.cpu + BitVec.ofNat 64 i) := by
      simp only [Region.Contains, blocksAccumulatorRegion] at inside
      simp only [Region.Contains, blocksStateRegion]
      exact ⟨inside.1, by omega⟩
    have inFrame : (blocksFrameRegion call.cpu).Contains (savedBase call.cpu + BitVec.ofNat 64 i) := by
      rw [savedBase_offset, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ call.frameExtent (24 + i) (by change 24 + i < 80; omega)
    exact call.stateStack _ ⟨inState, inFrame⟩
  · rw [call.lowKey]
    exact clampLow_lt _
  · rw [call.highKey]
    exact clampHigh_lt _
  · rw [call.highKey]
    exact clampHigh_divisible _

private theorem copy_length (n : Nat) : (tailCopyCode n).length = 5 * n := by
  have step : copyTailByte.length = 5 := by decide
  induction n with
  | zero => rfl
  | succ n ih => simp [tailCopyCode, ih, step, Nat.mul_succ]

private theorem cycle_length (n : Nat) : (blockCycle n).length ≤ 160 := by
  have math : arithmeticPath.length = 40 := by decide +kernel
  have clear : clearTail.length = 3 := by decide
  have select : selectTail.length = 2 := by decide
  unfold blockCycle cycleSetup
  have zero : zeroGuard.length = 2 := by decide
  have full : fullGuard.length = 2 := by decide
  simp only [List.length_append, zero, full, math, List.length_singleton]
  split
  · simp only [prepareTailCode, List.length_append, copy_length, clear, select]
    omega
  · simp

private theorem loop_length (n : Nat) : (blockLoop n).length ≤ 160 * n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases empty : n = 0
    · rw [blockLoop, if_pos empty]
      exact Nat.zero_le _
    · rw [blockLoop, if_neg empty, List.length_append]
      have one := cycle_length n
      have rest := ih (n - 16) (by omega)
      omega

def blocksStepBound (s : Cpu) : Nat := 160 * inputCount s + 28

theorem blocks_path_length (s : Cpu) : (blocksPath (inputCount s)).length ≤ blocksStepBound s := by
  have enter : blocksEnter.length = 15 := by decide
  have branch : zeroGuard.length = 2 := by decide
  have finish : blocksFinish.length = 11 := by decide
  have loop := loop_length (inputCount s)
  simp only [blocksPath, blocksStepBound, List.length_append, enter, branch, finish]
  omega

structure ExtensionFrame (before out : Cpu) : Prop where
  xmm : out.xmm = before.xmm
  fs : out.fsBase = before.fsBase
  gs : out.gsBase = before.gsBase
  mmx : out.mmx = before.mmx
  mxcsr : out.mxcsr = before.mxcsr

private theorem ExtensionFrame.refl (s : Cpu) : ExtensionFrame s s :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem ExtensionFrame.trans {s t u : Cpu} (one : ExtensionFrame s t) (two : ExtensionFrame t u) :
    ExtensionFrame s u := ⟨two.xmm.trans one.xmm, two.fs.trans one.fs, two.gs.trans one.gs,
      two.mmx.trans one.mmx, two.mxcsr.trans one.mxcsr⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 14000000 in
set_option maxErrors 8 in
private theorem local_extension {i : Instr} (form : LocalForm i) (s : Cpu) (live : s.ms = none) :
    ExtensionFrame s (step i s) := by
  cases form with
  | scalar known =>
    obtain ⟨op, len⟩ := i
    obtain ⟨shape, eq⟩ := known
    change op = shape.op at eq
    subst op
    cases shape <;> simp only [Crypto.X86_64.ScalarForm.op]
    all_goals
      simp (config := {decide := true}) [step, Op.lockIllegal, Cpu.stopped, live,
        Cpu.writeOperand, Cpu.readOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
        Cpu.writeMem, Cpu.halt, Cpu.undefBit, Cpu.popValue, Cpu.setRipChecked]
      repeat' split
      all_goals exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | conditional d r len same | multiply r len same =>
    subst i
    simp (config := {decide := true}) [step, Op.lockIllegal, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg,
      Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.setMdPair, Cpu.undefBit]
    all_goals exact ⟨rfl, rfl, rfl, rfl, rfl⟩

  | multiplyLow d r imm len same =>
    subst i
    cases imm <;>
      simp (config := {decide := true}) [step, Op.lockIllegal, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg,
        Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, imulrEncodable]
    all_goals exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | multiplyMemory ea len unlocked same =>
    subst i
    change ExtensionFrame s (step (Crypto.X86_64.mulOperand (.mem ea) len) s)
    rw [Crypto.X86_64.step_multiply_memory s ea len live unlocked]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem Replay.extension {bytes : List (Array UInt8)} {base : Word} {a : Authority} {s out : Cpu}
    {path : List Instr} {events : List Event} (run : Replay bytes base a s path events out) : ExtensionFrame s out := by
  induction run with
  | nil => exact .refl _
  | step live _ form _ _ _ ih => exact (local_extension form _ live).trans ih

def nativeAccumulator {base : Word} (call : BlocksInvocation base) (out : Cpu) : Nat :=
  stateAccumulator (byteView out.mem) (blocksStateRegion call.cpu).base

structure BlocksResult {base : Word} (call : BlocksInvocation base) (out : Cpu) : Prop where
  reference : nativeAccumulator call out % modulus =
    absorb (packWords (limb call.cpu 3) (limb call.cpu 4)) (nativeAccumulator call call.cpu)
      (paddedBlocks (messageAt (byteView call.cpu.mem) (blocksDataRegion call.cpu).base (inputCount call.cpu)) call.pad) % modulus
  reduced : nativeAccumulator call out < 4 * radix ^ 2 + radix
  returns : out.rip = call.cpu.mem.readSize .q (call.cpu.regs.get .rsp)
  stack : out.regs.get .rsp = call.cpu.regs.get .rsp + 8#64
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = call.cpu.regs.get (savedReg i)
  extra : ExtensionFrame call.cpu out
  unchanged : ∀ p, (blocksScope base call.cpu).protected p → ¬(blocksStackRegion call.cpu).Contains p →
    ¬(blocksAccumulatorRegion call.cpu).Contains p → out.mem.read p = call.cpu.mem.read p

attribute [local irreducible] blocksPath execute

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9800000 in
private theorem scheduled_blocks {base : Word} (call : BlocksInvocation base) (env : call.Environment) :
    ∃ out events, BlocksReplay base call.authority call.cpu (blocksPath (inputCount call.cpu)) events
        (execute (blocksPath (inputCount call.cpu)) call.cpu) ∧
      ScheduledExecution blocksInstructions base call.authority env 0 call.cpu events out ∧
      events.length ≤ blocksStepBound call.cpu ∧ BlocksResult call out ∧
      ∀ e ∈ events, CallAccess (blocksScope base call.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨events, replay⟩ := blocks_replay call.cpu call.pad call.pc call.image call.code call.entry call.grants
  have code (i : Nat) (hi : i < byteLength blocksInstructions) :
      (blocksScope base call.cpu).protected (base + BitVec.ofNat 64 i) :=
    .inl (.inr (.inr (caller_region_contains_offset _ call.codeExtent i hi)))
  obtain ⟨mem, actual, same⟩ := replay.scheduled env call.scopeRights code 0 call.cpu.mem (KeepsBorrowed.refl _ _)
  let final := execute (blocksPath (inputCount call.cpu)) call.cpu
  let out : Cpu := {final with mem := mem}
  have before : {call.cpu with mem := call.cpu.mem} = call.cpu := by cases call.cpu; rfl
  rw [before] at actual
  have serial := run_blocks call.cpu call.pad call.entry
  have accumulator : nativeAccumulator call out = nativeAccumulator call final := by
    unfold nativeAccumulator stateAccumulator
    let p := (blocksStateRegion call.cpu).base
    have word (i : Nat) (hi : i < 3) : (byteView out.mem).read64 (p + BitVec.ofNat 64 (8 * i)) =
        (byteView final.mem).read64 (p + BitVec.ofNat 64 (8 * i)) := by
      apply read64_eq_of_cells
      intro j
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have allowed := caller_region_contains_offset _ call.stateExtent (8 * i + j.val) (by
        change 8 * i + j.val < 64
        have := j.isLt
        omega)
      have read : mem.read (p + BitVec.ofNat 64 (8 * i + j.val)) =
          final.mem.read (p + BitVec.ofNat 64 (8 * i + j.val)) := same _ (.inr (.inl allowed))
      simp only [out, byteView, Arm64.Memory.ofFn, read]
    have zero : (byteView out.mem).read64 p = (byteView final.mem).read64 p := by simpa using word 0 (by decide)
    rw [zero, word 1 (by decide), word 2 (by decide)]
  have registers := replay.extension
  have extra : ExtensionFrame call.cpu out := ⟨registers.xmm, registers.fs, registers.gs, registers.mmx, registers.mxcsr⟩
  refine ⟨out, events, replay, actual, replay.event_count.trans_le (blocks_path_length _),
    ⟨by rw [accumulator]; exact serial.reference, by rw [accumulator]; exact serial.reduced, serial.returns,
      serial.stack, serial.live, serial.saved, extra, ?_⟩, replay.borrowed_accesses call.scopeRights⟩
  intro p held outsideStack outsideState
  exact (same p held).trans (serial.frame p (caller_outside_delta _ call.stackExtent p outsideStack)
    (caller_outside_delta _ call.accExtent p outsideState))

def blocksSpecification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := BlocksInvocation
  Environment := BlocksInvocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => blocksScope base c.cpu
  accesses := fun e => [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess := fun env => env.event
  permittedEnvironment := fun env => env.permitted
  result := BlocksResult
  stepBound := fun c => blocksStepBound c.cpu
  scheduled := fun {base} c env events out => ScheduledExecution blocksInstructions base c.authority env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    ScheduledExecution blocksInstructions base c.authority env 0 c.cpu events out ∧ cost = events.length
  samePublic a b := SameBlocks a.cpu b.cpu ∧
    a.cpu.mem.readSize .q (a.cpu.regs.get .rsp) = b.cpu.mem.readSize .q (b.cpu.regs.get .rsp)

namespace poly1305_blocks

def requirements : Stateless.Requirements := blocksSpecification.requirements

theorem equal : Stateless.Equal requirements := by
  refine blocksSpecification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨out, events, _, native, bound, result, allowed⟩ := scheduled_blocks call env
    exact ⟨out, events, native, bound, result, fun e he access ha => (List.mem_singleton.mp ha).symm ▸ allowed e he⟩
  · intro base a b envA envB same _
    obtain ⟨outA, obsA, serialA, actualA, _, _, _⟩ := scheduled_blocks a envA
    obtain ⟨outB, obsB, serialB, actualB, _, _, _⟩ := scheduled_blocks b envB
    rw [← blocks_public a.entry b.entry same.1 serialA serialB] at actualB
    exact ⟨outA, outB, obsA, obsA.length, ⟨actualA, rfl⟩, ⟨actualB, rfl⟩⟩
  · intro base call env profile events out cost h
    exact h.1

end poly1305_blocks
end Crypto.Poly1305.X86_64
