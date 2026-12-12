import Proofs.KzgRootsOfUnity.Qualified.ARMConvert

set_option autoImplicit false
set_option maxRecDepth 24000

namespace Crypto.Kzg.RootsOfUnity.Qualified.ARM64

open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (stackRegion stackRegion_aligned regionSlices_disjoint)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

set_option maxHeartbeats 3500000 in
theorem power_invocation {base : Word} {s t : State} {order : Nat}
    {events : List InstructionObservation} (a : ScopedInvocation base s order)
    (path : LinkedExecution (imageAt base) s events t)
    (pc : t.pc = powerBase base) (live : t.status = .Running) (stack : t.sp = locals s)
    (inPtr : t.readReg64 .x0 = s.readReg64 .x1) (expPtr : t.readReg64 .x1 = locals s)
    (outPtr : t.readReg64 .x2 = locals s + 32#64) (link : t.readReg64 .lr = base + 0x98#64)
    (canonical : (readLimbs t.mem (s.readReg64 .x1)).value < Crypto.Kzg.FrSub.modulus) :
    ∃ c : Crypto.Kzg.FrPow.ARM64.Invocation (powerBase base), c.cpu = t := by
  let input := Crypto.Kzg.FrPow.ARM64.baseRegion t
  let exponent := Crypto.Kzg.FrPow.ARM64.exponentRegion t
  let output := Crypto.Kzg.FrPow.ARM64.resultRegion t
  let scratch := Crypto.Kzg.FrPow.ARM64.scratchRegion t
  let code := Crypto.Kzg.FrPow.ARM64.codeRegion (powerBase base)
  let mul := Crypto.Kzg.FrMul.ARM64.programRegion (multiplyBase base)
  let pool := modulusPool base
  let one := Crypto.Kzg.FrPow.ARM64.oneRegion (powerBase base)
  have scratchEq : scratch = frameSlot s 0 192 := by
    rw [power_stack_slot]; change stackRegion t.sp 192 = _; rw [stack]
  have expEq : exponent = frameSlot s 192 32 := by
    change (⟨t.readReg64 .x1, 32⟩ : Region) = _
    rw [expPtr]; exact (exponent_slot s).symm
  have outEq : output = frameSlot s 224 32 := by
    rw [power_result_slot]; change (⟨t.readReg64 .x2, 32⟩ : Region) = _; rw [outPtr]
  have inEq : input = element (s.readReg64 .x1) 0 := by
    rw [first_region]; change (⟨t.readReg64 .x0, 32⟩ : Region) = _; rw [inPtr]
  have nonempty : 0 < order := by have h := size_bounds a.validOrder; omega
  have inputWithin : ∀ p, input.Contains p → (tableArea s order).Contains p := by
    rw [inEq]; exact fun _ p => element_contains a.destinationValid nonempty p
  have localSlot {off len : Nat} (fit : off + len ≤ 368) {p : Word}
      (h : (frameSlot s off len).Contains p) : (frameArea s).Contains p :=
    a.toInvocation.slotInside fit h
  have codeFixed : code ∈ fixedRegions base s := by simp [code, fixedRegions]
  have mulFixed : mul ∈ fixedRegions base s := by simp [mul, fixedRegions]
  have poolFixed : pool ∈ fixedRegions base s := by simp [pool, fixedRegions]
  have oneFixed : one ∈ fixedRegions base s := by simp [one, fixedRegions]
  have mulEq : Crypto.Kzg.FrPow.ARM64.multiplyRegion (powerBase base) = mul := by
    simp [Crypto.Kzg.FrPow.ARM64.multiplyRegion, power_multiply, mul]
  have poolEq : Crypto.Kzg.FrPow.ARM64.constantsRegion (powerBase base) = pool := by
    simp [Crypto.Kzg.FrPow.ARM64.constantsRegion, power_multiply, pool, modulusPool]
  have stackSeparate {r : Region} (fixed : r ∈ fixedRegions base s) {p : Word}
      (h : (frameArea s).Contains p) (member : r.Contains p) : False :=
    a.stackFixed r fixed p ⟨h, member⟩
  have stackShared {p : Word} (h : (frameArea s).Contains p) (regions :
      code.Contains p ∨ mul.Contains p ∨ pool.Contains p ∨ one.Contains p ∨ input.Contains p) : False := by
    rcases regions with member | member | member | member | member
    · exact stackSeparate codeFixed h member
    · exact stackSeparate mulFixed h member
    · exact stackSeparate poolFixed h member
    · exact stackSeparate oneFixed h member
    · exact a.localSeparate p ⟨h, inputWithin p member⟩
  have localAlign := a.toInvocation.localAlignment
  have localCapacity := a.toInvocation.localSpace
  refine ⟨{
    cpu := t
    ready := live
    pc := pc
    code := path.keeps_code (a.loaded .power)
    multiply := by change (Crypto.Kzg.FrMul.ARM64.program (Crypto.Kzg.FrPow.ARM64.productBase (powerBase base))).CodeLoaded t.mem; rw [power_multiply]; exact path.keeps_code (a.loaded .multiply)
    stackAvailable := by rw [stack]; omega
    stackAligned := by simp [State.spAligned, stack, aligned_mask localAlign]
    savedAligned := by
      rw [stack]
      exact aligned_mask (stackRegion_aligned _ 96 localAlign (by decide) (by omega))
    returnAligned := by rw [link]; exact add_aligned (by decide) (by have h := a.sourceAlignment; omega) (by decide)
    inputAligned := by rw [Crypto.Kzg.FrPow.ARM64.baseRegion, inPtr]; exact a.outputAlignment
    exponentAligned := by change (t.readReg64 .x1).toNat % 8 = 0; rw [expPtr]; omega
    resultAligned := by
      change (t.readReg64 .x2).toNat % 8 = 0
      rw [outPtr]
      exact add_aligned (by decide) (by omega) (by decide)
    codeValid := a.validFixed _ codeFixed
    multiplyValid := mulEq.symm ▸ a.validFixed _ mulFixed
    constantsValid := poolEq.symm ▸ a.validFixed _ poolFixed
    constantsAligned := ?_
    oneValid := a.validFixed _ oneFixed
    inputValid := by change input.Valid; rw [inEq]; exact element_valid a.destinationValid nonempty
    exponentValid := by change exponent.Valid; rw [expEq]; exact a.toInvocation.slotValid (by decide : 192 + 32 ≤ 368)
    resultValid := by change output.Valid; rw [outEq]; exact a.toInvocation.slotValid (by decide : 224 + 32 ≤ 368)
    stackShared := ?_
    resultShared := ?_
    stackResult := ?_
    readInput := fun p h => (readable_after path p 1) (a.tableRead p (inputWithin p h))
    readExponent := by
      change ∀ p, exponent.Contains p → _
      rw [expEq]
      exact fun _ h => a.toInvocation.stackReadLater path (localSlot (by decide : 192 + 32 ≤ 368) h)
    readOne := fun _ h => a.toInvocation.sharedReadLater path oneFixed h
    readConstants := by rw [poolEq]; exact fun _ h => a.toInvocation.sharedReadLater path poolFixed h
    readStack := by
      change ∀ p, scratch.Contains p → _
      rw [scratchEq]
      exact fun _ h => a.toInvocation.stackReadLater path (localSlot (by decide : 0 + 192 ≤ 368) h)
    writeStack := by
      change ∀ p, scratch.Contains p → _
      rw [scratchEq]
      exact fun _ h => a.toInvocation.stackWriteLater path (localSlot (by decide : 0 + 192 ≤ 368) h)
    writeResult := by
      change ∀ p, output.Contains p → _
      rw [outEq]
      exact fun _ h => a.toInvocation.stackWriteLater path (localSlot (by decide : 224 + 32 ≤ 368) h)
    canonical := by rw [Crypto.Kzg.FrPow.ARM64.baseRegion, inPtr]; exact canonical
    oneValue := by
      change readLimbs t.mem one.base = _
      rw [a.fixedLimbs path oneFixed (by change 32 ≤ 32; decide)]
      exact a.powerOneBytes
    constantsValue := by
      rw [poolEq, a.fixedLimbs path poolFixed (by change 32 ≤ 40; decide)]
      exact a.modulusBytes
    inverseValue := by
      rw [poolEq, a.fixedWord path poolFixed (offset := 32) (by change 32 + 8 ≤ 40; decide)]
      exact a.inverseBytes }, rfl⟩
  · rw [poolEq]
    change (base + BitVec.ofInt 64 arm64MultiplyDelta +
      BitVec.ofNat 64 Crypto.Kzg.FrMul.arm64ModulusOffset).toNat % 8 = 0
    rw [BitVec.add_assoc]
    exact add_aligned (by decide) a.sourceAlignment (by decide +kernel)
  · change ∀ p, scratch.Contains p → _
    rw [scratchEq]
    intro p h shared
    have expanded : code.Contains p ∨ (Crypto.Kzg.FrPow.ARM64.multiplyRegion (powerBase base)).Contains p ∨
        (Crypto.Kzg.FrPow.ARM64.constantsRegion (powerBase base)).Contains p ∨
        one.Contains p ∨ input.Contains p ∨ exponent.Contains p := shared
    rw [mulEq, poolEq, expEq] at expanded
    rcases expanded with e | e | e | e | e | e
    · exact stackShared (localSlot (by decide : 0 + 192 ≤ 368) h) (.inl e)
    · exact stackShared (localSlot (by decide : 0 + 192 ≤ 368) h) (.inr (.inl e))
    · exact stackShared (localSlot (by decide : 0 + 192 ≤ 368) h) (.inr (.inr (.inl e)))
    · exact stackShared (localSlot (by decide : 0 + 192 ≤ 368) h) (.inr (.inr (.inr (.inl e))))
    · exact stackShared (localSlot (by decide : 0 + 192 ≤ 368) h) (.inr (.inr (.inr (.inr e))))
    · exact regionSlices_disjoint _ _ _ _ _ a.toInvocation.frameValid
        (by change 0 + 192 ≤ 192; decide) (by change 192 + 32 ≤ 368; decide) p ⟨h, e⟩
  · change ∀ p, output.Contains p → _
    rw [outEq]
    intro p h shared
    have expanded : code.Contains p ∨ (Crypto.Kzg.FrPow.ARM64.multiplyRegion (powerBase base)).Contains p ∨
        (Crypto.Kzg.FrPow.ARM64.constantsRegion (powerBase base)).Contains p ∨
        one.Contains p ∨ input.Contains p ∨ exponent.Contains p := shared
    rw [mulEq, poolEq, expEq] at expanded
    rcases expanded with e | e | e | e | e | e
    · exact stackShared (localSlot (by decide : 224 + 32 ≤ 368) h) (.inl e)
    · exact stackShared (localSlot (by decide : 224 + 32 ≤ 368) h) (.inr (.inl e))
    · exact stackShared (localSlot (by decide : 224 + 32 ≤ 368) h) (.inr (.inr (.inl e)))
    · exact stackShared (localSlot (by decide : 224 + 32 ≤ 368) h) (.inr (.inr (.inr (.inl e))))
    · exact stackShared (localSlot (by decide : 224 + 32 ≤ 368) h) (.inr (.inr (.inr (.inr e))))
    · exact regionSlices_disjoint _ _ _ _ _ a.toInvocation.frameValid
        (by change 192 + 32 ≤ 224; decide) (by change 224 + 32 ≤ 368; decide) p ⟨e, h⟩
  · change scratch.Disjoint output
    rw [scratchEq, outEq]
    exact regionSlices_disjoint _ _ _ _ _ a.toInvocation.frameValid
      (by change 0 + 192 ≤ 224; decide) (by change 224 + 32 ≤ 368; decide)


set_option maxHeartbeats 3500000 in
theorem run_power {base : Word} {s t : State} {order : Nat}
    {events : List InstructionObservation} (a : ScopedInvocation base s order)
    (path : LinkedExecution (imageAt base) s events t)
    (pc : t.pc = base + 0x88#64) (live : t.status = .Running) (stack : t.sp = locals s)
    (destination : t.readReg64 .x19 = s.readReg64 .x1)
    (canonical : (readLimbs t.mem (s.readReg64 .x1)).value < Crypto.Kzg.FrSub.modulus) :
    ∃ c : Crypto.Kzg.FrPow.ARM64.Invocation (powerBase base),
      ∃ prepared power, prepared.length = 4 ∧ LinkedExecution (imageAt base) t prepared c.cpu ∧
        LinkedExecution (imageAt base) c.cpu power (Crypto.Kzg.FrPow.ARM64.powerResult c.cpu) ∧
        power.length ≤ Crypto.Kzg.FrPow.ARM64.stepBound ∧
        Crypto.Kzg.FrPow.ARM64.Result c (Crypto.Kzg.FrPow.ARM64.powerResult c.cpu) ∧
        c.cpu.mem = t.mem ∧ c.cpu.sp = locals s ∧
        c.cpu.readReg64 .x0 = s.readReg64 .x1 ∧ c.cpu.readReg64 .x1 = locals s ∧
        c.cpu.readReg64 .x2 = locals s + 32#64 ∧ c.cpu.readReg64 .lr = base + 0x98#64 ∧
        c.cpu.readReg64 .x19 = t.readReg64 .x19 ∧ c.cpu.readReg64 .x20 = t.readReg64 .x20 ∧
        LinkedExecution (imageAt base) t (powerEvents base (locals s) ++ [Callee.pow.event base (locals s)]) c.cpu := by
  let u := withPower t
  have operands := power_path pc (path.keeps_code (a.loaded .roots)) live
  have prepared := path.append operands
  have fields := power_fields t
  have callPC : u.pc = base + BitVec.ofNat 64 Callee.pow.offset := by
    rw [show u.pc = t.pc + 12#64 from fields.2.1, pc, BitVec.add_assoc]; rfl
  have callLive : u.status = .Running := fields.2.2.2.2.2.2.2.2.trans live
  have branch := Callee.pow.path callPC (prepared.keeps_code (a.loaded .roots)) callLive
  have entered := Callee.pow.enters callPC
  let v := Callee.pow.enter u
  have inPtr : v.readReg64 .x0 = s.readReg64 .x1 :=
    (Callee.passes_argument .pow u 0 (by decide)).trans (fields.2.2.1.trans destination)
  have expPtr : v.readReg64 .x1 = locals s :=
    (Callee.passes_argument .pow u 1 (by decide)).trans (fields.2.2.2.1.trans stack)
  have outPtr : v.readReg64 .x2 = locals s + 32#64 :=
    (Callee.passes_argument .pow u 2 (by decide)).trans
      (fields.2.2.2.2.1.trans (congrArg (· + 32#64) stack))
  have sameMem : v.mem = t.mem := entered.2.2.2.1.trans fields.2.2.2.2.2.2.2.1
  have sameStack : v.sp = locals s := entered.2.2.1.trans (fields.1.trans stack)
  obtain ⟨c, exactCPU⟩ := power_invocation a (prepared.append branch) entered.1
    (entered.2.2.2.2.trans callLive) sameStack inPtr expPtr outPtr entered.2.1
    (by rw [sameMem]; exact canonical)
  obtain ⟨trace, size, serial, _⟩ := Crypto.Kzg.FrPow.ARM64.paired c c
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨c, _, trace, ?_, exactCPU.symm ▸ operands.append branch, lift_power serial,
    size.trans_le (Crypto.Kzg.FrPow.ARM64.count_bound _),
    Crypto.Kzg.FrPow.ARM64.transport_result c rfl (fun _ _ => rfl), ?_⟩
  · simp [Crypto.HMACSHA256.ARM64.decodedEvents_length, preparePower]
  rw [exactCPU]
  refine ⟨sameMem, sameStack, inPtr, expPtr, outPtr, entered.2.1,
    (Callee.passes_argument .pow u 19 (by decide)).trans fields.2.2.2.2.2.1,
    (Callee.passes_argument .pow u 20 (by decide)).trans fields.2.2.2.2.2.2.1, ?_⟩
  have segment := operands.append branch
  rw [power_events pc, Callee.observation .pow callPC, fields.1, stack] at segment
  exact segment

end Crypto.Kzg.RootsOfUnity.Qualified.ARM64
