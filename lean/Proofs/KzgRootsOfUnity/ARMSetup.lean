import Proofs.KzgRootsOfUnity.ARMPowerInvoke

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.ARM64

open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (InstructionObservation ModeledCPUABI nonvolatile caller_outside_delta)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside read64_eq_of_cells)
open Crypto.Kzg.FrPow (ExponentWords)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs)

def savedRegisters (s : State) : Region := regionSlice (frameArea s) 224 96

structure SetupFacts (base : Word) (before after : State) (k : Nat) : Prop where
  path : ∃ events, events.length ≤ 272 ∧ LinkedExecution (imageAt base) before events after
  pc : after.pc = base + 0x80#64
  stack : after.sp = locals before
  outPointer : after.readReg64 .x19 = before.readReg64 .x0
  orderReg : after.readReg64 .x20 = BitVec.ofNat 64 (2 ^ k)
  live : after.status = .Running
  generatorValue : (readLimbs after.mem (locals before + 32#64)).value = encodeValue generator
  exponentValue : ∀ i : Fin 4,
    after.mem.read64 (locals before + BitVec.ofNat 64 (8 * i.val)) =
      (ExponentWords.ofNat (exponent (2 ^ k))).word i
  saves : ∀ p, (savedRegisters before).Contains p → after.mem.cells p = (frameMem before 96).cells p
  phases : ∃ prepared, PreludeResult base (enterState before) prepared k ∧
    ∃ borrow : State → Crypto.Baseline.BorrowScope,
    ∃ child : Crypto.Kzg.FrFromU64.ARM64.Invocation (fromU64Base base) borrow,
      child.cpu = generatorCallState prepared ∧
      child.cpu.readReg64 .lr = base + 0x80#64 ∧
      after = Crypto.Kzg.FrFromU64.ARM64.finished child.cpu

private theorem generator_scope_regions {s t : State} (stack : t.sp = locals s)
    (out : t.readReg64 .x0 = locals s + 32#64) :
    Crypto.Kzg.FrFromU64.ARM64.stackRegion t = regionSlice (frameArea s) 32 128 ∧
      Crypto.Kzg.FrFromU64.ARM64.outputRegion t = regionSlice (frameArea s) 192 32 := by
  constructor
  · rw [lower_generator_area, Crypto.Kzg.FrFromU64.ARM64.stackRegion]
    unfold Crypto.Kzg.FrFromU64.ARM64.locals
    rw [stack]
    rfl
  · rw [scratch_argument, Crypto.Kzg.FrFromU64.ARM64.outputRegion, out]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in
theorem setup {base : Word} {s : State} {k : Nat} (call : Invocation base s (2 ^ k))
    (lower : 1 ≤ k) (upper : k ≤ 32) : ∃ t, SetupFacts base s t k := by
  have roots := call.loaded .roots (.inl rfl)
  obtain ⟨entryEvents, entryLength, entryPath⟩ := enter_path s call.save_grants call.pc roots call.live
  obtain ⟨inPc, inSp, inMem, inStatus, output, count⟩ := enter_state (s := s)
  have firstPc : (enterState s).pc = base + 0x28#64 := inPc.trans (congrArg (· + 0x28#64) call.pc)
  obtain ⟨prepared, ready⟩ := prepare_exponent lower upper (count.trans call.input) firstPc
    (entryPath.keeps_code roots) (inStatus.trans call.live) (call.prelude_grants entryPath)
  obtain ⟨prepEvents, prepLength, prepPath⟩ := ready.path
  have front := entryPath.append prepPath
  obtain ⟨branchPath, calledPc, calledLink⟩ := from_u64_site ready.pc (front.keeps_code roots) ready.live
  let called := generatorCallState prepared
  have calledSp : called.sp = locals s := ready.stack.trans inSp
  have calledOut : called.readReg64 .x0 = locals s + 32#64 := by
    change prepared.readReg64 .x0 = _
    rw [ready.arg, inSp]
  have calledLive : called.status = .Running := ready.live
  have complete := front.append branchPath
  obtain ⟨g, same⟩ := generator_invocation call complete calledPc calledSp calledOut calledLink calledLive
  have seven : g.cpu.readReg64 .x1 = 7#64 := by rw [same]; exact ready.seven
  have valueProof := generate g seven
  rw [same] at valueProof
  obtain ⟨childEvents, childLength, childPath⟩ := valueProof.path
  have frameOrder : prepared.readReg64 .x20 = BitVec.ofNat 64 (2 ^ k) :=
    (ready.registers.regs 20#5 (by decide)).trans (count.trans call.input)
  have frameOutput : prepared.readReg64 .x19 = s.readReg64 .x0 :=
    (ready.registers.regs 19#5 (by decide)).trans output
  let t := Crypto.Kzg.FrFromU64.ARM64.finished called
  have atGenerator : t.pc = base + 0x80#64 := valueProof.returns.trans calledLink
  have reachOutput : t.readReg64 .x19 = s.readReg64 .x0 :=
    (congrFun valueProof.abi.nonvolatile (1 : Fin 13)).trans frameOutput
  have reachOrder : t.readReg64 .x20 = BitVec.ofNat 64 (2 ^ k) :=
    (congrFun valueProof.abi.nonvolatile (2 : Fin 13)).trans frameOrder
  obtain ⟨childStack, childOut⟩ := generator_scope_regions calledSp calledOut
  have frameExp (p : Word) (member : (regionSlice (frameArea s) 160 32).Contains p) :
      t.mem.cells p = called.mem.cells p := by
    apply valueProof.frame
    · rw [childStack]
      exact fun inside => regionSlices_disjoint _ _ _ _ _ call.frameValid
        (by change 32 + 128 ≤ 160; decide) (by change 160 + 32 ≤ 320; decide) p ⟨inside, member⟩
    · rw [childOut]
      exact fun inside => regionSlices_disjoint _ _ _ _ _ call.frameValid
        (by change 160 + 32 ≤ 192; decide) (by change 192 + 32 ≤ 320; decide) p ⟨member, inside⟩
  have frameSaved (p : Word) (member : (savedRegisters s).Contains p) :
      t.mem.cells p = called.mem.cells p := by
    apply valueProof.frame
    · rw [childStack]
      exact fun inside => regionSlices_disjoint _ _ _ _ _ call.frameValid
        (by change 32 + 128 ≤ 224; decide) (by change 224 + 96 ≤ 320; decide) p ⟨inside, member⟩
    · rw [childOut]
      exact fun inside => regionSlices_disjoint _ _ _ _ _ call.frameValid
        (by change 192 + 32 ≤ 224; decide) (by change 224 + 96 ≤ 320; decide) p ⟨inside, member⟩
  refine ⟨t, ⟨_, ?_, complete.append childPath⟩, atGenerator, valueProof.abi.stack.trans calledSp,
    reachOutput, reachOrder, valueProof.live, ?_, ?_, ?_, ?_⟩
  · simp only [List.length_append, entryLength, prepLength, List.length_singleton]
    omega
  · rw [← calledOut]
    exact valueProof.value
  · intro i
    have wordKept : t.mem.read64 (locals s + BitVec.ofNat 64 (8 * i.val)) =
        called.mem.read64 (locals s + BitVec.ofNat 64 (8 * i.val)) := by
      apply read64_eq_of_cells
      intro j
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      apply frameExp
      rw [scratch_exponent]
      apply Crypto.ARM64.Imported.caller_region_contains_offset _ (by
        rw [← scratch_exponent]; exact regionSlice_valid _ _ _ call.frameValid (by change 160 + 32 ≤ 320; decide))
      change 8 * i.val + j.val < 32
      have := i.isLt
      have := j.isLt
      omega
    rw [wordKept, ← inSp]
    exact ready.word i
  · intro p member
    rw [frameSaved p member]
    change prepared.mem.cells p = _
    obtain ⟨w, memory⟩ := ready.memory
    rw [memory, inSp, inMem, writeLimbs]
    have valid := regionSlice_valid (frameArea s) 160 32 call.frameValid (by change 160 + 32 ≤ 320; decide)
    have apart : ¬(regionSlice (frameArea s) 160 32).Contains p := fun inside =>
      regionSlices_disjoint _ _ _ _ _ call.frameValid (by change 160 + 32 ≤ 224; decide)
        (by change 224 + 96 ≤ 320; decide) p ⟨inside, member⟩
    exact writeWords_outside _ _ _ 4 _ (by simpa only [scratch_exponent] using caller_outside_delta _ valid p apart)
  · refine ⟨prepared, ready, _, g, same, ?_, ?_⟩
    · rw [same]
      exact calledLink
    · rw [same]

end Crypto.Kzg.RootsOfUnity.ARM64
