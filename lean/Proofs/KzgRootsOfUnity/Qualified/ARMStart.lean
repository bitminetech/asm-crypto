import Proofs.KzgRootsOfUnity.Qualified.ARMPower
import Proofs.KzgRootsOfUnity.Qualified.ARMFirst
import Proofs.KzgRootsOfUnity.Qualified.ARMLoop

set_option autoImplicit false
set_option maxRecDepth 24000

namespace Crypto.Kzg.RootsOfUnity.Qualified.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (instructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (InstructionObservation ModeledCPUABI caller_region_contains_offset caller_outside_delta)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (nativeSaved)
open Crypto.HMACSHA256 (regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside frameMem)
open Crypto.Kzg.FrPow (ExponentWords limb)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open EthLib.Base.ByteOrder (ofLE ofLE_toLE)
open EthLib.Cryptography.Bls (Fr)

theorem limbs_value {m : Arm64.Memory} {address : Word} {n : Nat}
    (bound : n < 2 ^ 256)
    (words : ∀ i : Fin 4, m.read64 (address + BitVec.ofNat 64 (8 * i.val)) = limb n i.val) :
    (readLimbs m address).value = n := by
  have w0 := words 0
  have w1 := words 1
  have w2 := words 2
  have w3 := words 3
  change m.read64 (address + 0#64) = limb n 0 at w0
  rw [BitVec.add_zero] at w0
  change m.read64 (address + 8#64) = limb n 1 at w1
  change m.read64 (address + 16#64) = limb n 2 at w2
  change m.read64 (address + 24#64) = limb n 3 at w3
  unfold readLimbs Crypto.P256.ModAdd.Words.value
  rw [w0, w1, w2, w3]
  simp only [limb, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  change n / 1 % 2^64 + 2^64 * (n / 2^64 % 2^64) +
      (2^64)^2 * (n / 2^128 % 2^64) + (2^64)^3 * (n / 2^192 % 2^64) = n
  omega

theorem generator_encoding :
    Crypto.Kzg.FrFromU64.referenceValue 7#64 = Crypto.Kzg.FrInverse.encodeValue generator := by
  decide +kernel

theorem generator_value {m : Arm64.Memory} {p : Word}
    (bytes : Crypto.Kzg.FrFromU64.ARM64.encode (readLimbs m p) =
      Crypto.Kzg.FrFromU64.referenceBytes 7#64) :
    (readLimbs m p).value = Crypto.Kzg.FrInverse.encodeValue generator := by
  have encoded := congrArg ofLE bytes
  have fit : (readLimbs m p).value < 256 ^ 32 := (readLimbs m p).value_lt
  have canonical := Crypto.Kzg.FrInverse.encoded_canonical generator
  change ofLE (EthLib.Base.ByteOrder.toLE 32 (readLimbs m p).value) =
    ofLE (EthLib.Base.ByteOrder.toLE 32 (Crypto.Kzg.FrFromU64.referenceValue 7#64)) at encoded
  rw [ofLE_toLE, ofLE_toLE, Nat.mod_eq_of_lt fit] at encoded
  have fitGenerator : Crypto.Kzg.FrInverse.encodeValue generator < 256 ^ 32 :=
    canonical.trans (by decide +kernel : Crypto.Kzg.FrSub.modulus < 256 ^ 32)
  exact encoded.trans ((congrArg (fun n : Nat => n % 256 ^ 32) generator_encoding).trans
    (Nat.mod_eq_of_lt fitGenerator))

theorem power_value {base : Word} (c : Crypto.Kzg.FrPow.ARM64.Invocation base) (order : Nat)
    (input : Crypto.Kzg.FrPow.ARM64.inputValue c.cpu = Crypto.Kzg.FrInverse.encodeValue generator)
    (exponent : (Crypto.Kzg.FrPow.ARM64.exponentAt c.cpu).value = exponent order) :
    Crypto.Kzg.FrPow.ARM64.resultValue c.cpu (Crypto.Kzg.FrPow.ARM64.powerResult c.cpu) =
      Crypto.Kzg.FrInverse.encodeValue (root order) := by
  rw [c.execute.raw, input, exponent, Crypto.Kzg.FrInverse.decode_encodeValue, root]


def saveArea (s : State) : Region := frameSlot s 272 96

theorem saveArea_valid {base : Word} {s : State} {order : Nat} (a : Invocation base s order) :
    (saveArea s).Valid :=
  a.slotValid (by decide : 272 + 96 ≤ 368)

theorem saveArea_inside {base : Word} {s : State} {order : Nat}
    (a : Invocation base s order) {p : Word} (h : (saveArea s).Contains p) : (frameArea s).Contains p :=
  a.slotInside (by decide : 272 + 96 ≤ 368) h

theorem slice_away_saves {base : Word} {s : State} {order off len : Nat}
    (a : Invocation base s order) (fit : off + len ≤ 272) {p : Word} (h : (saveArea s).Contains p) :
    ¬(frameSlot s off len).Contains p := by
  intro member
  exact regionSlices_disjoint _ _ _ _ _ a.frameValid fit (by change 272 + 96 ≤ 368; decide) p ⟨member, h⟩

structure BeforeTable (base : Word) (s out : State) (order : Nat) : Prop where
  path : ∃ events, events.length ≤ 281 + Crypto.Kzg.FrPow.ARM64.stepBound ∧
    LinkedExecution (imageAt base) s events out
  pc : out.pc = base + 0x98#64
  stack : out.sp = locals s
  live : out.status = .Running
  destination : out.readReg64 .x19 = s.readReg64 .x1
  orderReg : out.readReg64 .x20 = BitVec.ofNat 64 order
  point : (readLimbs out.mem (locals s + 32#64)).value = Crypto.Kzg.FrInverse.encodeValue (root order)
  saves : ∀ p, (saveArea s).Contains p → out.mem.cells p = (frameMem s 96).cells p

structure BeforeTableTrace (base : Word) (s out : State) (order : Nat) : Prop where
  staged : ∃ before k,
    order = 2 ^ k ∧ 1 ≤ k ∧ k ≤ 32 ∧
    LinkedExecution (imageAt base) (entered s) (preludeTrace (entered s)) before ∧
    ∃ (c : Crypto.Kzg.FrFromU64.ARM64.Invocation (fromU64Base base)), ∃ left body right,
      Crypto.Kzg.FrFromU64.ARM64.Path c left body right ∧
      (left ++ [instructionObservation Crypto.Kzg.FrFromU64.ARM64.call
        (Crypto.Kzg.FrFromU64.ARM64.entered c.cpu)] ++ body ++ right).length ≤ 243 ∧
      LinkedExecution (imageAt base) before
        (generatorEvents base (locals s) ++ [Callee.convert.event base (locals s)]) c.cpu ∧
      c.cpu.sp = locals s ∧ c.cpu.readReg64 .x0 = locals s + 64#64 ∧
      (Crypto.Kzg.FrFromU64.ARM64.outputRegion c.cpu).base = s.readReg64 .x1 ∧ c.cpu.readReg64 .lr = base + 0x88#64 ∧
      ∃ (d : Crypto.Kzg.FrPow.ARM64.Invocation (powerBase base)),
        LinkedExecution (imageAt base) (Crypto.Kzg.FrFromU64.ARM64.finished c.cpu)
          (powerEvents base (locals s) ++ [Callee.pow.event base (locals s)]) d.cpu ∧
        d.cpu.sp = locals s ∧ d.cpu.readReg64 .x0 = s.readReg64 .x1 ∧
        d.cpu.readReg64 .x1 = locals s ∧ d.cpu.readReg64 .x2 = locals s + 32#64 ∧
        d.cpu.readReg64 .lr = base + 0x98#64 ∧
        (Crypto.Kzg.FrPow.ARM64.exponentAt d.cpu).value = exponent order ∧
        Crypto.Kzg.FrPow.ARM64.powerResult d.cpu = out

set_option maxHeartbeats 4500000 in
theorem before_table {base : Word} {s : State} {order : Nat} (a : ScopedInvocation base s order) :
    ∃ out, BeforeTable base s out order ∧ BeforeTableTrace base s out order := by
  obtain ⟨k, low, high, rfl⟩ := a.validOrder
  obtain ⟨_, entrySize, entry⟩ := a.toInvocation.entryPath
  have enteredFields := entered_fields s
  have entryOrder := enteredFields.2.2.2.2.2.trans a.orderValue
  have entryPC : (entered s).pc = base + 0x28#64 := by rw [enteredFields.1, a.pc]
  have entryLive := enteredFields.2.2.1.trans a.live
  obtain ⟨t, prelude⟩ := prepare_exponent low high entryOrder entryPC
    (entry.keeps_code (a.loaded .roots)) entryLive (a.preludeGrants entry)
  obtain ⟨_, preludeSize, preludePath⟩ := prelude.path
  have prep := entry.append preludePath
  have localStack := prelude.stack.trans enteredFields.2.1
  have dest : t.readReg64 .x19 = s.readReg64 .x1 :=
    (prelude.registers.regs 19 (by decide)).trans enteredFields.2.2.2.2.1
  have orderReg : t.readReg64 .x20 = BitVec.ofNat 64 (2 ^ k) :=
    (prelude.registers.regs 20 (by decide)).trans entryOrder
  obtain ⟨c, before, body, after, converted, ⟨_, prepareSize, prepare⟩, convertSize, input, output,
    conversion, returnAddress, convertStack, convertDest, convertOrder, convertMemory, convertFrame, convertInput, convertEdge⟩ :=
    run_conversion a prep prelude.pc prelude.live localStack dest
  let u := Crypto.Kzg.FrFromU64.ARM64.finished c.cpu
  have conversionPath := prepare.append (lift_from_u64 converted.linked)
  have convertedStack : u.sp = locals s := conversion.abi.stack.trans convertStack
  have convertedDest : u.readReg64 .x19 = s.readReg64 .x1 :=
    (conversion.abi.x18_to_x30 19 (by decide)).trans (convertDest.trans dest)
  have convertedOrder : u.readReg64 .x20 = BitVec.ofNat 64 (2 ^ k) :=
    (conversion.abi.x18_to_x30 20 (by decide)).trans (convertOrder.trans orderReg)
  have gen : (readLimbs u.mem (s.readReg64 .x1)).value = Crypto.Kzg.FrInverse.encodeValue generator :=
    generator_value (by simpa only [output, input] using conversion.bytes)
  have canonical : (readLimbs u.mem (s.readReg64 .x1)).value < Crypto.Kzg.FrSub.modulus :=
    gen ▸ Crypto.Kzg.FrInverse.encoded_canonical generator
  let expRegion := frameSlot s 192 32
  have expBase : expRegion.base = locals s := congrArg Region.base (exponent_slot s)
  have expValid : expRegion.Valid := a.toInvocation.slotValid (by decide : 192 + 32 ≤ 368)
  have childStack : Crypto.Kzg.FrFromU64.ARM64.stackRegion c.cpu = frameSlot s 64 128 := by
    rw [conversion_stack_slot]
    change Crypto.HMACSHA256.stackRegion c.cpu.sp 128 = _
    rw [convertStack]
  have outputRegionEq : Crypto.Kzg.FrFromU64.ARM64.outputRegion c.cpu = ⟨s.readReg64 .x1, 32⟩ := by
    change (⟨(Crypto.Kzg.FrFromU64.ARM64.outputRegion c.cpu).base, 32⟩ : Region) = _
    rw [output]
  have nonempty : 0 < 2 ^ k := by have h := size_bounds a.validOrder; omega
  have generatorRegion : frameSlot s 256 8 = ⟨t.sp + 64#64, 8⟩ := by
    rw [localStack]; exact generator_slot s
  have keepExponent : ∀ p, expRegion.Contains p → u.mem.cells p = t.mem.cells p := by
    intro p member
    have awayStack : ¬(Crypto.Kzg.FrFromU64.ARM64.stackRegion c.cpu).Contains p := by
      rw [childStack]
      intro hit
      exact regionSlices_disjoint _ _ _ _ _ a.toInvocation.frameValid
        (by change 64 + 128 ≤ 192; decide) (by change 192 + 32 ≤ 368; decide) p ⟨hit, member⟩
    have awayOutput : ¬(Crypto.Kzg.FrFromU64.ARM64.outputRegion c.cpu).Contains p := by
      rw [outputRegionEq, ← first_region]
      intro hit
      exact a.localSeparate p ⟨a.toInvocation.slotInside (by decide : 192 + 32 ≤ 368) member,
        element_contains a.destinationValid nonempty hit⟩
    have awayGenerator : ¬(frameSlot s 256 8).Contains p := by
      intro hit
      exact regionSlices_disjoint _ _ _ _ _ a.toInvocation.frameValid
        (by change 192 + 32 ≤ 256; decide) (by change 256 + 8 ≤ 368; decide) p ⟨member, hit⟩
    have delta := caller_outside_delta _ (a.toInvocation.slotValid (by decide : 256 + 8 ≤ 368)) p awayGenerator
    rw [generatorRegion] at delta
    rw [convertFrame p awayStack awayOutput, convertMemory]
    simpa [Crypto.HMACSHA256.ARM64.writeWords] using
      writeWords_outside t.mem (t.sp + 64#64) (fun _ => 7#64) 1 p delta
  have expWords : ∀ i : Fin 4, u.mem.read64 (locals s + BitVec.ofNat 64 (8 * i.val)) =
      limb (exponent (2 ^ k)) i.val := by
    intro i
    rw [← expBase]
    have source : t.mem.read64 (expRegion.base + BitVec.ofNat 64 (8 * i.val)) = limb (exponent (2 ^ k)) i.val := by
      rw [expBase, ← enteredFields.2.1]
      exact prelude.word i
    apply Eq.trans _ source
    apply read64_eq_of_cells
    intro j
    apply keepExponent
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ expValid _ (by change 8 * i.val + j.val < 32; omega)
  have expValue := limbs_value (exponent_fits (2 ^ k)) expWords
  obtain ⟨d, preparePow, tracePow, prepPowSize, preparedPow, powered, powerSize, resultPow,
    powMem, powStack, powInput, powExp, powOut, powReturn, powDest, powOrder, powEdge⟩ :=
    run_power a conversionPath (conversion.returns.trans returnAddress) conversion.running convertedStack
      convertedDest canonical
  let v := Crypto.Kzg.FrPow.ARM64.powerResult d.cpu
  have point := power_value d (2 ^ k) (by
    rw [Crypto.Kzg.FrPow.ARM64.inputValue, Crypto.Kzg.FrPow.ARM64.baseRegion, powInput, powMem]
    exact gen) (by
      change (readLimbs d.cpu.mem (d.cpu.readReg64 .x1)).value = _
      rw [powExp, powMem]; exact expValue)
  have publicExponent : (Crypto.Kzg.FrPow.ARM64.exponentAt d.cpu).value = exponent (2 ^ k) := by
    change (readLimbs d.cpu.mem (d.cpu.readReg64 .x1)).value = _
    rw [powExp, powMem]; exact expValue
  refine ⟨v, ⟨⟨_, ?_, conversionPath.append (preparedPow.append powered)⟩,
    resultPow.returnAddress.trans powReturn, resultPow.abi.stack.trans powStack, resultPow.running,
    ?_, ?_, ?_, ?_⟩, ⟨t, k, rfl, low, high, prelude.canonical, c, before, body, after, converted, convertSize,
      convertEdge, convertStack, convertInput, output, returnAddress, d, powEdge, powStack, powInput, powExp, powOut,
      powReturn, publicExponent, rfl⟩⟩
  · simp only [List.length_append] at prepareSize convertSize ⊢
    omega
  · exact (resultPow.abi.x18_to_x30 19 (by decide)).trans
      (powDest.trans convertedDest)
  · exact (resultPow.abi.x18_to_x30 20 (by decide)).trans
      (powOrder.trans convertedOrder)
  · unfold Crypto.Kzg.FrPow.ARM64.resultValue Crypto.Kzg.FrPow.ARM64.resultRegion at point
    rwa [powOut] at point
  · intro p saved
    have powStackRegion : Crypto.Kzg.FrPow.ARM64.scratchRegion d.cpu = frameSlot s 0 192 := by
      rw [power_stack_slot]
      change Crypto.HMACSHA256.stackRegion d.cpu.sp 192 = _
      rw [powStack]
    have powOutputRegion : Crypto.Kzg.FrPow.ARM64.resultRegion d.cpu = frameSlot s 224 32 := by
      rw [power_result_slot]
      change (⟨d.cpu.readReg64 .x2, 32⟩ : Region) = _
      rw [powOut]
    have saveOutsideScratch : ¬(Crypto.Kzg.FrPow.ARM64.scratchRegion d.cpu).Contains p := by
      rw [powStackRegion]
      exact slice_away_saves a.toInvocation (by decide : 0 + 192 ≤ 272) saved
    have saveOutsideResult : ¬(Crypto.Kzg.FrPow.ARM64.resultRegion d.cpu).Contains p := by
      rw [powOutputRegion]
      exact slice_away_saves a.toInvocation (by decide : 224 + 32 ≤ 272) saved
    have saveOutsideConvert : ¬(Crypto.Kzg.FrFromU64.ARM64.stackRegion c.cpu).Contains p := by
      rw [childStack]
      exact slice_away_saves a.toInvocation (by decide : 64 + 128 ≤ 272) saved
    have saveOutsideOutput : ¬(Crypto.Kzg.FrFromU64.ARM64.outputRegion c.cpu).Contains p := by
      rw [outputRegionEq, ← first_region]
      exact fun h => a.localSeparate p
        ⟨saveArea_inside a.toInvocation saved, element_contains a.destinationValid nonempty h⟩
    have saveOutsideGenerator := slice_away_saves a.toInvocation (by decide : 256 + 8 ≤ 272) saved
    have genDelta := caller_outside_delta _ (a.toInvocation.slotValid (by decide : 256 + 8 ≤ 368)) p saveOutsideGenerator
    rw [generatorRegion] at genDelta
    have saveOutsideExponent := slice_away_saves a.toInvocation (by decide : 192 + 32 ≤ 272) saved
    have expDelta := caller_outside_delta _ expValid p saveOutsideExponent
    rw [expBase, ← enteredFields.2.1] at expDelta
    obtain ⟨w, stored⟩ := prelude.memory
    rw [d.execute.frame p saveOutsideScratch saveOutsideResult, powMem,
      convertFrame p saveOutsideConvert saveOutsideOutput, convertMemory]
    have generatorStable : (t.mem.write64 (t.sp + 64#64) 7#64).cells p = t.mem.cells p := by
      simpa [Crypto.HMACSHA256.ARM64.writeWords] using
        writeWords_outside t.mem (t.sp + 64#64) (fun _ => 7#64) 1 p genDelta
    rw [generatorStable, stored, Crypto.P256.ModAdd.ARM64.writeLimbs,
      writeWords_outside _ _ _ _ _ expDelta, enteredFields.2.2.2.1]


set_option maxHeartbeats 4500000 in
theorem start_loop {base : Word} {s t : State} {order : Nat}
    (a : ScopedInvocation base s order) (start : BeforeTable base s t order) :
    ∃ u, (∃ events, events.length ≤ 289 + Crypto.Kzg.FrPow.ARM64.stepBound ∧
      LinkedExecution (imageAt base) s events u) ∧
      LoopInputs base u order 1 ∧ u.readReg64 .x19 = s.readReg64 .x1 ∧ u.sp = locals s ∧
      (∀ p, (saveArea s).Contains p → u.mem.cells p = (frameMem s 96).cells p) ∧
      FirstGrants t (oneTableAddress base) ∧
      LinkedExecution (imageAt base) t (decodedEvents setFirst t) u := by
  obtain ⟨events, size, path⟩ := start.path
  have bounds := size_bounds a.validOrder
  have nonempty : 0 < order := by omega
  let first := element (s.readReg64 .x1) 0
  have firstEq : first = ⟨t.readReg64 .x19, 32⟩ := by rw [start.destination]; exact first_region _
  have firstValid : first.Valid := element_valid a.destinationValid nonempty
  have firstIn : ∀ p, first.Contains p → (tableArea s order).Contains p :=
    fun _ h => element_contains a.destinationValid nonempty h
  have oneFixed : rootOne base ∈ fixedRegions base s := by simp [fixedRegions]
  have oneValid := a.validFixed _ oneFixed
  have separate : first.Disjoint (rootOne base) :=
    fun p h => a.outputFixed _ oneFixed p ⟨firstIn p h.1, h.2⟩
  have firstGrants : FirstGrants t (oneTableAddress base) := by
    refine ⟨?_, ?_⟩
    · intro i
      exact Crypto.ARM64.Imported.caller_region_read _ _ oneValid
        (fun _ h => a.toInvocation.sharedReadLater path oneFixed h) _ _
        (by change 8 * i.val + 8 ≤ 32; omega)
    · intro i
      have address := congrArg Region.base firstEq
      change first.base = t.readReg64 .x19 at address
      rw [← address]
      exact Crypto.ARM64.Imported.caller_region_write _ _ firstValid
        (fun p h => (writable_after path p 1).trans (a.tableWrite p (firstIn p h))) _ _
        (by change 8 * i.val + 8 ≤ 32; omega)
  have oneValue := (a.fixedLimbs path oneFixed (by change 32 ≤ 32; decide)).trans a.oneBytes
  have initial := first_table start.pc start.live (path.keeps_code (a.loaded .roots)) firstGrants
    (firstEq ▸ firstValid) oneValid (firstEq ▸ separate) oneValue
  let u := Crypto.ARM64.Imported.runDecoded setFirst t
  obtain ⟨_, firstSize, firstPath⟩ := initial.path
  have joined := path.append firstPath
  have dest := initial.destination.trans start.destination
  have stack := initial.stack.trans start.stack
  have point : pointRegion u = frameSlot s 224 32 := by
    rw [power_result_slot, pointRegion, stack]
  have pointValid : (pointRegion u).Valid := by
    rw [point]; exact a.toInvocation.slotValid (by decide : 224 + 32 ≤ 368)
  have pointIn : ∀ p, (pointRegion u).Contains p → (frameArea s).Contains p := by
    rw [point]; exact fun _ h => a.toInvocation.slotInside (by decide : 224 + 32 ≤ 368) h
  have literal : modulusPool base ∈ fixedRegions base s := by simp [fixedRegions]
  have table : outputRegion (u.readReg64 .x19) order = tableArea s order := by rw [dest]; rfl
  have stable := Crypto.Kzg.FrPow.RISCV64.block_read_same (pointRegion u) pointValid
    (by change 32 ≤ 32; decide) (fun p h =>
      initial.frame p (fun hit => a.localSeparate p ⟨pointIn p h, firstIn p (firstEq.symm ▸ hit)⟩))
  change readLimbs u.mem (pointRegion u).base = readLimbs t.mem (pointRegion u).base at stable
  have pointValue : (readLimbs u.mem (pointRegion u).base).value =
      Crypto.Kzg.FrInverse.encodeValue (root order) := by
    rw [stable, point, power_result_slot]; exact start.point
  refine ⟨u, ⟨_, by simp only [List.length_append, firstSize]; omega, joined⟩, ?_, dest, stack, ?_, firstGrants, initial.canonical⟩
  swap
  · intro p saved
    exact (initial.frame p (fun hit => a.localSeparate p
      ⟨saveArea_inside a.toInvocation saved, firstIn p (firstEq.symm ▸ hit)⟩)).trans (start.saves p saved)
  refine ⟨initial.pc, initial.order.trans start.orderReg, initial.index, by decide, by omega, bounds.2,
    initial.live, joined.keeps_code (a.loaded .roots), joined.keeps_code (a.loaded .multiply),
    table.symm ▸ a.destinationValid, pointValid, a.validFixed _ literal, ?_, ?_, ?_, ?_, ?_, ?_, pointValue,
    (a.fixedLimbs joined literal (by change 32 ≤ 40; decide)).trans a.modulusBytes,
    (a.fixedWord joined literal (offset := 32) (by change 32 + 8 ≤ 40; decide)).trans a.inverseBytes,
    prefix_one (by rw [initial.destination]; exact initial.value)⟩
  · intro p h
    exact readable_after joined p 1 (a.tableRead p (table ▸ h))
  · intro p h
    exact (writable_after joined p 1).trans (a.tableWrite p (table ▸ h))
  · exact fun p h => a.toInvocation.stackReadLater joined (pointIn p h)
  · exact fun _ h => a.toInvocation.sharedReadLater joined literal h
  · exact fun p h => a.localSeparate p ⟨pointIn p h.1, table ▸ h.2⟩
  · exact fun p h => a.outputFixed _ literal p ⟨table ▸ h.2, h.1⟩

end Crypto.Kzg.RootsOfUnity.Qualified.ARM64
