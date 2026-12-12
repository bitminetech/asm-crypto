import Proofs.KzgRootsOfUnity.Qualified.ARMOperands
import Proofs.KzgRootsOfUnity.Qualified.ARMProduct

set_option autoImplicit false
set_option maxRecDepth 24000

namespace Crypto.Kzg.RootsOfUnity.Qualified.ARM64

open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation caller_region_contains_offset)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (stackRegion stackRegion_aligned regionSlices_disjoint disjoint_subsets)
open Crypto.Kzg.FrFromU64.ARM64 (inputRegion radixRegion)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open EthLib.Base.ByteOrder (ofLE ofLE_toLE)

theorem size_bounds {order : Nat} (valid : ValidOrder order) : 2 ≤ order ∧ order ≤ 2 ^ 32 := by
  obtain ⟨k, low, high, rfl⟩ := valid
  exact ⟨Nat.pow_le_pow_right (by decide : 0 < 2) low, Nat.pow_le_pow_right (by decide : 0 < 2) high⟩

theorem add_aligned {base offset : Word} {alignment : Nat} (divides : alignment ∣ 2 ^ 64)
    (left : base.toNat % alignment = 0) (right : offset.toNat % alignment = 0) :
    (base + offset).toNat % alignment = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ divides, Nat.add_mod, left, right]
  simp

theorem first_region (p : Word) : element p 0 = ⟨p, 32⟩ := by
  simp [element, Crypto.Kzg.RootsOfUnity.outputRegion, Crypto.HMACSHA256.regionSlice]

set_option maxHeartbeats 3500000 in
theorem conversion_invocation {base : Word} {s t : State} {order : Nat} {events : List InstructionObservation}
    (a : ScopedInvocation base s order) (path : LinkedExecution (imageAt base) s events t)
    (pc : t.pc = fromU64Base base) (live : t.status = .Running) (stack : t.sp = locals s)
    (inPtr : t.readReg64 .x0 = locals s + 64#64) (outPtr : t.readReg64 .x1 = s.readReg64 .x1)
    (link : t.readReg64 .lr = base + 0x88#64) :
    ∃ c : Crypto.Kzg.FrFromU64.ARM64.Invocation (fromU64Base base), c.cpu = t := by
  let source := inputRegion t
  let output := Crypto.Kzg.FrFromU64.ARM64.outputRegion t
  let scratch := Crypto.Kzg.FrFromU64.ARM64.stackRegion t
  let radix := generatorRadix base
  let mul := Crypto.Kzg.FrMul.ARM64.programRegion (multiplyBase base)
  let pool := modulusPool base
  let code := Crypto.Kzg.FrFromU64.ARM64.codeRegion (fromU64Base base)
  have sourceEq : source = frameSlot s 256 8 := by rw [generator_slot]; change (⟨_, 8⟩ : Region) = _; rw [inPtr]
  have scratchEq : scratch = frameSlot s 64 128 := by
    rw [conversion_stack_slot]
    change (⟨t.sp - 128#64, 128⟩ : Region) = _
    rw [stack]; rfl
  have outputEq : output = element (s.readReg64 .x1) 0 := by rw [first_region]; change (⟨_, 32⟩ : Region) = _; rw [outPtr]
  have nonempty : 0 < order := by have h := size_bounds a.validOrder; omega
  have sourceWithin : ∀ p, source.Contains p → (frameArea s).Contains p := by
    rw [sourceEq]
    exact fun _ p => a.toInvocation.slotInside (by decide : 256 + 8 ≤ 368) p
  have scratchWithin : ∀ p, scratch.Contains p → (frameArea s).Contains p := by
    rw [scratchEq]
    exact fun _ p => a.toInvocation.slotInside (by decide : 64 + 128 ≤ 368) p
  have outputWithin : ∀ p, output.Contains p → (tableArea s order).Contains p := by
    rw [outputEq]
    exact fun _ p => element_contains a.destinationValid nonempty p
  have codeFixed : code ∈ fixedRegions base s := by simp [code, fixedRegions]
  have poolFixed : pool ∈ fixedRegions base s := by simp [pool, fixedRegions]
  have radixFixed : radix ∈ fixedRegions base s := by simp [radix, fixedRegions]
  have mulFixed : mul ∈ fixedRegions base s := by simp [mul, fixedRegions]
  have fromMul : Crypto.Kzg.FrFromU64.ARM64.multiplyRegion (fromU64Base base) = mul := by
    simp [Crypto.Kzg.FrFromU64.ARM64.multiplyRegion, call_from_u64_multiply, mul]
  have fromPool : Crypto.Kzg.FrFromU64.ARM64.constantsRegion (fromU64Base base) = pool := by
    simp [Crypto.Kzg.FrFromU64.ARM64.constantsRegion, call_from_u64_multiply, pool, modulusPool]
  have stackSeparate {r : Region} (fixed : r ∈ fixedRegions base s) : scratch.Disjoint r :=
    disjoint_subsets (a.stackFixed _ fixed) scratchWithin (fun _ p => p)
  have outputSeparate {r : Region} (fixed : r ∈ fixedRegions base s) : output.Disjoint r :=
    disjoint_subsets (a.outputFixed _ fixed) outputWithin (fun _ p => p)
  have separateOutput : output.Disjoint (frameArea s) :=
    disjoint_subsets (fun p h => a.localSeparate p h.symm) outputWithin (fun _ p => p)
  have sourceAside : scratch.Disjoint source := by
    rw [scratchEq, sourceEq]
    exact regionSlices_disjoint _ _ _ _ _ a.toInvocation.frameValid (by decide)
      (by change 256 + 8 ≤ 368; decide)
  have localAlign := a.toInvocation.localAlignment
  have localCapacity := a.toInvocation.localSpace
  have stackAligned : t.spAligned = true := by simp [State.spAligned, stack, aligned_mask localAlign]
  refine ⟨{
    cpu := t
    pc := pc
    live := live
    image := path.keeps_code (a.loaded .fromU64)
    multiplyImage := by rw [call_from_u64_multiply]; exact path.keeps_code (a.loaded .multiply)
    stackAligned := stackAligned
    savedAligned := by
      rw [stack]
      exact aligned_mask (stackRegion_aligned _ 96 localAlign (by decide) (by omega))
    localAligned := by
      change (t.sp - 128#64) &&& 15#64 = 0#64
      rw [stack]
      exact aligned_mask (stackRegion_aligned _ 128 localAlign (by decide) (by omega))
    returnAligned := by rw [link]; exact add_aligned (by decide) (by have h := a.sourceAlignment; omega) (by decide)
    radixAligned := ?_
    inputAligned := ?_
    outputAligned := by rw [Crypto.Kzg.FrFromU64.ARM64.outputRegion, outPtr]; exact a.outputAlignment
    constantAligned := ?_
    codeValid := a.validFixed _ codeFixed
    stackValid := by change scratch.Valid; rw [scratchEq]; exact a.toInvocation.slotValid (by decide : 64 + 128 ≤ 368)
    inputValid := by change source.Valid; rw [sourceEq]; exact a.toInvocation.slotValid (by decide : 256 + 8 ≤ 368)
    radixValid := a.validFixed _ radixFixed
    outputValid := by change output.Valid; rw [outputEq]; exact element_valid a.destinationValid nonempty
    multiplyValid := fromMul.symm ▸ a.validFixed _ mulFixed
    constantsValid := fromPool.symm ▸ a.validFixed _ poolFixed
    stackInput := sourceAside
    outputInput := disjoint_subsets separateOutput (fun _ p => p) sourceWithin
    stackRadix := stackSeparate radixFixed
    stackOutput := fun p h => separateOutput p ⟨h.2, scratchWithin p h.1⟩
    stackCode := stackSeparate codeFixed
    stackMultiply := fromMul.symm ▸ stackSeparate mulFixed
    stackConstants := fromPool.symm ▸ stackSeparate poolFixed
    outputCode := outputSeparate codeFixed
    outputMultiply := fromMul.symm ▸ outputSeparate mulFixed
    outputConstants := fromPool.symm ▸ outputSeparate poolFixed
    outputRadix := outputSeparate radixFixed
    readInput := fun p h => a.toInvocation.stackReadLater path (sourceWithin p h)
    readRadix := fun _ h => a.toInvocation.sharedReadLater path radixFixed h
    readConstants := by rw [fromPool]; exact fun _ h => a.toInvocation.sharedReadLater path poolFixed h
    readStack := fun p h => a.toInvocation.stackReadLater path (scratchWithin p h)
    writeStack := fun p h => a.toInvocation.stackWriteLater path (scratchWithin p h)
    writeOutput := fun p h => (writable_after path p 1).trans (a.tableWrite p (outputWithin p h))
    radixMatch := by change (readLimbs t.mem radix.base).value = _; rw [a.fixedLimbs path radixFixed (by change 32 ≤ 32; decide)]; exact a.radixBytes
    constantsMatch := by rw [fromPool, a.fixedLimbs path poolFixed (by change 32 ≤ 40; decide)]; exact a.modulusBytes
    inverseMatch := by rw [fromPool, a.fixedWord path poolFixed (offset := 32) (by change 32 + 8 ≤ 40; decide)]; exact a.inverseBytes }, rfl⟩
  · change (base + BitVec.ofInt 64 arm64FromU64Delta +
      BitVec.ofNat 64 Crypto.Kzg.FrFromU64.arm64R2Offset).toNat % 8 = 0
    rw [BitVec.add_assoc]
    exact add_aligned (by decide) a.sourceAlignment (by decide +kernel)
  · change (t.readReg64 .x0).toNat % 8 = 0
    rw [inPtr]
    exact add_aligned (by decide) (by omega) (by decide)
  · rw [fromPool]
    change (base + BitVec.ofInt 64 arm64MultiplyDelta +
      BitVec.ofNat 64 Crypto.Kzg.FrMul.arm64ModulusOffset).toNat % 8 = 0
    rw [BitVec.add_assoc]
    exact add_aligned (by decide) a.sourceAlignment (by decide +kernel)


theorem Callee.passes_argument (c : Callee) (s : State) (r : BitVec 5) (h : r ≠ 30#5) :
    (c.enter s).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  cases c <;> simp [Callee.enter, Callee.branch, fromU64Call, powerCall, multiplyCall,
    Crypto.ChaCha20.ARM64.execute, Arm64.execInstWithSvc, State.advancePC, State.setPC,
    State.writeReg64, State.readReg64, State.writeReg, State.readReg,
    Arm64.RegFile.write, Arm64.RegFile.read, h]

set_option maxHeartbeats 3500000 in
theorem run_conversion {base : Word} {s t : State} {order : Nat}
    {events : List InstructionObservation} (a : ScopedInvocation base s order)
    (path : LinkedExecution (imageAt base) s events t)
    (pc : t.pc = base + 0x74#64) (live : t.status = .Running) (stack : t.sp = locals s)
    (destination : t.readReg64 .x19 = s.readReg64 .x1) :
    ∃ c : Crypto.Kzg.FrFromU64.ARM64.Invocation (fromU64Base base),
      ∃ before body after, Crypto.Kzg.FrFromU64.ARM64.Path c before body after ∧
        (∃ prepared, prepared.length = events.length + 5 ∧ LinkedExecution (imageAt base) s prepared c.cpu) ∧
        (before ++ [instructionObservation Crypto.Kzg.FrFromU64.ARM64.call
          (Crypto.Kzg.FrFromU64.ARM64.entered c.cpu)] ++ body ++ after).length ≤ 243 ∧
        Crypto.Kzg.FrFromU64.ARM64.inputValue c.cpu = 7#64 ∧
        (Crypto.Kzg.FrFromU64.ARM64.outputRegion c.cpu).base = s.readReg64 .x1 ∧
        Crypto.Kzg.FrFromU64.ARM64.Result c (Crypto.Kzg.FrFromU64.ARM64.finished c.cpu) ∧
        c.cpu.readReg64 .lr = base + 0x88#64 ∧ c.cpu.sp = locals s ∧
        c.cpu.readReg64 .x19 = t.readReg64 .x19 ∧ c.cpu.readReg64 .x20 = t.readReg64 .x20 ∧
        c.cpu.mem = t.mem.write64 (t.sp + 64#64) 7#64 ∧
        (∀ p, ¬(Crypto.Kzg.FrFromU64.ARM64.stackRegion c.cpu).Contains p →
          ¬(Crypto.Kzg.FrFromU64.ARM64.outputRegion c.cpu).Contains p →
          (Crypto.Kzg.FrFromU64.ARM64.finished c.cpu).mem.cells p = c.cpu.mem.cells p) ∧
        c.cpu.readReg64 .x0 = locals s + 64#64 ∧
        LinkedExecution (imageAt base) t
          (generatorEvents base (locals s) ++ [Callee.convert.event base (locals s)]) c.cpu := by
  have stackAligned : t.spAligned = true := by
    simp [State.spAligned, stack, aligned_mask a.toInvocation.localAlignment]
  let slot := frameSlot s 256 8
  have inside : ∀ p, slot.Contains p → (frameArea s).Contains p :=
    fun _ p => a.toInvocation.slotInside (by decide : 256 + 8 ≤ 368) p
  have slotValid : slot.Valid := a.toInvocation.slotValid (by decide : 256 + 8 ≤ 368)
  have writable := Crypto.ARM64.Imported.caller_region_write t.mem slot slotValid
    (fun p member => a.toInvocation.stackWriteLater path (inside p member)) 0 8
    (by change 0 + 8 ≤ 8; decide)
  have address : slot.base = t.sp + 64#64 := by rw [stack]; exact congrArg Region.base (generator_slot s)
  have canWrite : t.mem.canWrite (t.sp + 64#64) 8 = true := by simpa [address] using writable
  let u := withGenerator t
  have generator := generator_path pc (path.keeps_code (a.loaded .roots)) live stackAligned canWrite
  have prepared := path.append generator
  have fields := generator_fields t
  have callPC : u.pc = base + BitVec.ofNat 64 Callee.convert.offset := by
    rw [show u.pc = t.pc + 16#64 from fields.2.1, pc, BitVec.add_assoc]; rfl
  have callLive : u.status = .Running := fields.2.2.2.2.2.2.trans live
  have enter := Callee.convert.path callPC (prepared.keeps_code (a.loaded .roots)) callLive
  have entered := Callee.convert.enters callPC
  let v := Callee.convert.enter u
  have inPtr : v.readReg64 .x0 = locals s + 64#64 := by
    rw [show v.readReg64 .x0 = u.readReg64 .x0 from Callee.passes_argument .convert u 0 (by decide)]
    exact fields.2.2.1.trans (congrArg (· + 64#64) stack)
  have outPtr : v.readReg64 .x1 = s.readReg64 .x1 := by
    rw [show v.readReg64 .x1 = u.readReg64 .x1 from Callee.passes_argument .convert u 1 (by decide)]
    exact fields.2.2.2.1.trans destination
  obtain ⟨c, exactCPU⟩ := conversion_invocation a (prepared.append enter) entered.1
    (entered.2.2.2.2.trans callLive) (entered.2.2.1.trans (fields.1.trans stack)) inPtr outPtr entered.2.1
  have inputValue : Crypto.Kzg.FrFromU64.ARM64.inputValue c.cpu = 7#64 := by
    rw [Crypto.Kzg.FrFromU64.ARM64.inputValue, exactCPU, entered.2.2.2.1, inPtr, ← stack]
    change (t.mem.write64 (t.sp + 64#64) 7#64).read64 (t.sp + 64#64) = 7#64
    simpa [Crypto.HMACSHA256.ARM64.writeWords] using Crypto.HMACSHA256.ARM64.writeWords_word t.mem (t.sp + 64#64) (fun _ => 7#64) 1 0 (by decide) (by decide)
  have ready := Crypto.Kzg.FrFromU64.ARM64.call_ready c
  obtain ⟨output, memory, value, returned, running⟩ := ready.multiply
  have frame := Crypto.Kzg.FrFromU64.ARM64.return_frame ready output memory
  obtain ⟨before, body, after, trace⟩ := Crypto.Kzg.FrFromU64.ARM64.actual_path c ready returned running frame
  have bound : (before ++ [instructionObservation Crypto.Kzg.FrFromU64.ARM64.call
          (Crypto.Kzg.FrFromU64.ARM64.entered c.cpu)] ++ body ++ after).length ≤ 243 := by
    simp only [List.length_append, List.length_singleton, trace.entry.event_count,
      trace.multiply.event_count, trace.tail.event_count]
    rw [Crypto.Kzg.FrMul.ARM64.verified_code.1]
    decide +kernel
  refine ⟨c, before, body, after, trace, ⟨_, ?_, exactCPU.symm ▸ prepared.append enter⟩, bound, inputValue,
    by rw [Crypto.Kzg.FrFromU64.ARM64.outputRegion, exactCPU]; exact outPtr,
    Crypto.Kzg.FrFromU64.ARM64.serial_result ready output memory value running frame, And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))))⟩
  · simp [Crypto.HMACSHA256.ARM64.decodedEvents_length, prepareGenerator]
  · exact exactCPU.symm ▸ entered.2.1
  · exact exactCPU.symm ▸ entered.2.2.1.trans (fields.1.trans stack)
  · exact exactCPU.symm ▸ (Callee.passes_argument .convert u 19 (by decide)).trans fields.2.2.2.2.1
  · exact exactCPU.symm ▸ (Callee.passes_argument .convert u 20 (by decide)).trans fields.2.2.2.2.2.1
  · exact exactCPU.symm ▸ entered.2.2.2.1
  · intro p notStack notOutput
    rw [frame.memory, memory, Crypto.P256.ModAdd.ARM64.writeLimbs,
      Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ _ _
        (Crypto.ARM64.Imported.caller_outside_delta _ c.outputValid p notOutput)]
    exact ready.frame p notStack
  · exact exactCPU.symm ▸ inPtr
  · have segment := generator.append enter
    rw [generator_events pc stackAligned canWrite, Callee.observation .convert callPC,
      fields.1, stack] at segment
    exact exactCPU.symm ▸ segment

end Crypto.Kzg.RootsOfUnity.Qualified.ARM64
