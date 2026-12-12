import Proofs.Ed25519Sign.ARM64ScalarNative
import Proofs.Ed25519ScalarReduce.ARMBlocks

namespace Crypto.Ed25519.Sign.ARM64.Scalar

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Reference.SHA512Block (Word)
open Crypto.HMACSHA256 (regionSlice_inside stackRegion_valid)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Ed25519.ScalarReduce.ARM64 (limbs_of_cells)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.AES128CTR.ARM64 (PublicRegisters)

structure Input (slot : Slot) (base root signature : Word) (scope : BorrowScope) (s : State) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (stageStart slot.stage)
  live : s.status = .Running
  sp : s.sp = root - 576#64
  modulus : s.readReg64 .x21 = base + 5912#64
  output : s.readReg64 .x20 = signature
  code : (program base).CodeLoaded s.mem
  codeOwned : ∀ i < 300, scope.protected (base + BitVec.ofNat 64 i)
  align : base.toNat % 8 = 0
  stack : HashStack root s.mem
  images : Reduce.Images base root s.mem
  destination : Destination root base signature s.mem
  owned : Reduce.Footprint scope base root
  signatureOwned : ∀ p, (⟨signature, 64⟩ : Region).Contains p → scope.exclusive p

namespace Input

theorem destinationAt {slot base root signature scope} {s entry : State} (q : Input slot base root signature scope s)
    (cells : SameCellsOn scope.protected s.mem entry.mem) : Destination root base signature entry.mem :=
  ⟨q.destination.valid, q.destination.aligned,
    fun p h => (canWrite_cells_eq _ _ p 1 (fun i hi => by
      have : i = 0 := by omega
      subst i
      simpa using cells p (.inr (q.signatureOwned p h)))).symm.trans (q.destination.write p h),
    q.destination.frame, q.destination.pool, q.destination.text⟩

theorem leftOwned {slot base root signature scope s} (q : Input slot base root signature scope s) :
    ∀ p, (leftArea slot root).Contains p → scope.protected p := by
  intro p h
  exact .inr (q.owned.frame p (regionSlice_inside _ _ _ (stackRegion_valid root 1792 q.stack.space)
    (by change 1216 + slot.leftOffset + 32 ≤ 1792; cases slot <;> decide) p h))

theorem rightOwned {slot base root signature scope s} (q : Input slot base root signature scope s) :
    ∀ p, (rightArea slot base root).Contains p → scope.protected p := by
  intro p h
  have frame := stackRegion_valid root 1792 q.stack.space
  cases slot with
  | multiply => exact .inr (q.owned.frame p (regionSlice_inside _ _ _ frame (by decide : 1216 + 288 + 32 ≤ 1792) p h))
  | unscale =>
    have pool : (modulusArea base).Valid := poolRegion_eq base ▸ q.images.pool.valid
    exact q.owned.pool p (poolRegion_eq base ▸ regionSlice_inside _ _ _ pool (by decide : 72 + 32 ≤ 136) p h)
  | add => exact .inr (q.owned.frame p (regionSlice_inside _ _ _ frame (by decide : 1216 + 128 + 32 ≤ 1792) p h))

theorem resultOwned {slot base root signature scope s} (q : Input slot base root signature scope s) :
    ∀ p, (resultArea slot root signature).Contains p → scope.exclusive p := by
  intro p h
  have frame := stackRegion_valid root 1792 q.stack.space
  cases slot with
  | multiply => exact q.owned.frame p (regionSlice_inside _ _ _ frame (by decide : 1216 + 320 + 32 ≤ 1792) p h)
  | unscale => exact q.owned.frame p (regionSlice_inside _ _ _ frame (by decide : 1216 + 128 + 32 ≤ 1792) p h)
  | add => exact q.signatureOwned p (regionSlice_inside _ _ _ q.destination.valid (by decide : 32 + 32 ≤ 64) p h)

theorem limbsAt {scope : BorrowScope} {s entry : State}
    (cells : SameCellsOn scope.protected s.mem entry.mem) (r : Region)
    (width : r.bytes = 32) (valid : r.Valid) (owned : ∀ p, r.Contains p → scope.protected p) :
    readLimbs entry.mem r.base = readLimbs s.mem r.base := by
  apply limbs_of_cells
  intro i
  exact (cells _ (owned _ (caller_region_contains_offset _ valid _ (by rw [width]; exact i.isLt)))).symm

end Input

private theorem publicArguments {slot base rootL rootR signatureL signatureR scopeL scopeR} {s t entryL entryR : State}
    (left : Input slot base rootL signatureL scopeL s) (right : Input slot base rootR signatureR scopeR t)
    (same : s.sp = t.sp) (sameSignature : signatureL = signatureR)
    (projectionL : CPUProjection entryL = CPUProjection (childEntry slot.stage s))
    (projectionR : CPUProjection entryR = CPUProjection (childEntry slot.stage t)) :
    PublicRegisters [0#5, 1#5, 2#5, 3#5, 30#5] entryL entryR := by
  obtain ⟨pcL, spL, _, lhsL, rhsL, modL, outputL, linkL⟩ :=
    setup slot base signatureL s entryL left.pc left.modulus left.output projectionL
  obtain ⟨pcR, spR, _, lhsR, rhsR, modR, outputR, linkR⟩ :=
    setup slot base signatureR t entryR right.pc right.modulus right.output projectionR
  refine ⟨pcL.trans pcR.symm, spL.trans (same.trans spR.symm), ?_⟩
  intro r h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · rw [show entryL.readReg64 (.gpr 0#5) = entryL.readReg64 .x0 from rfl,
      show entryR.readReg64 (.gpr 0#5) = entryR.readReg64 .x0 from rfl, lhsL, lhsR, same]
  · rw [show entryL.readReg64 (.gpr 1#5) = entryL.readReg64 .x1 from rfl,
      show entryR.readReg64 (.gpr 1#5) = entryR.readReg64 .x1 from rfl, rhsL, rhsR, same]
  · exact modL.trans modR.symm
  · rw [show entryL.readReg64 (.gpr 3#5) = entryL.readReg64 .x3 from rfl,
      show entryR.readReg64 (.gpr 3#5) = entryR.readReg64 .x3 from rfl, outputL, outputR, same, sameSignature]
  · exact linkL.trans linkR.symm

namespace Product

open Crypto.Ed25519.ScalarMul.ARM64.Standard (Invocation Result scopeAt)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2200000 in
theorem stage {kind : Product} {base root signature scope} {s : State}
    (q : Input kind.slot base root signature scope s)
    (challengeBound : kind = .challenge → (readLimbs s.mem (s.sp + 288#64)).value < Crypto.Ed25519.ScalarAdd.order)
    (env : BorrowEnvironment scope (fun _ => True)) (tick : Nat) :
    ∃ out events, ∃ c : Invocation (mulBase base),
      (∀ fpcr, Schedule env tick ⟨s, fpcr⟩ events ⟨out, fpcr⟩) ∧
      events.length ≤ (stageSetup kind.slot.stage).length + 225 ∧
      out.pc = base + BitVec.ofNat 64 (stageSite kind.slot.stage + 4) ∧
      c.cpu.sp = s.sp ∧
      c.cpu.readReg64 .x3 = kind.slot.resultAddress s.sp signature ∧
      Result c out ∧
      (∀ p, scope.protected p → ¬(resultArea kind.slot root signature).Contains p →
        out.mem.cells p = s.mem.cells p) ∧
      CPUProjection c.cpu = CPUProjection (childEntry kind.slot.stage s) ∧
      SameCellsOn scope.protected s.mem c.cpu.mem ∧
      ∃ tail, events = dispatchTrace kind.slot.stage base s.sp ++ tail ∧
        Replay (Crypto.Ed25519.ScalarMul.ARM64.program (mulBase base)) c.cpu
          Crypto.Ed25519.ScalarMul.ARM64.code tail (Crypto.Ed25519.ScalarMul.ARM64.execute c.cpu) := by
  obtain ⟨entry, front, frontRun, count, view, held, frontAccess, trace⟩ :=
    dispatch_scheduled kind.slot.stage q.pc q.live q.code q.codeOwned env tick
  have areas := regions kind.slot base root signature s entry q.pc q.sp q.modulus q.output view
  have movedStack := q.stack.transfer (fun p h => (held p (.inr (q.owned.frame p h))).symm)
  have movedImages := q.images.transfer q.owned held
  have movedDestination := q.destinationAt held
  have bound : kind = .challenge → (readLimbs entry.mem (s.sp + 288#64)).value < Crypto.Ed25519.ScalarAdd.order := by
    intro h
    subst kind
    have rhs := (setup Product.challenge.slot base signature s entry q.pc q.modulus q.output view).2.2.2.2.1
    change entry.readReg64 .x1 = s.sp + 288#64 at rhs
    rw [← rhs]
    let r : Region := ⟨entry.readReg64 .x1, 32⟩
    have valid : r.Valid := Eq.mp (congrArg Region.Valid areas.2.1.symm) (geometry q.stack q.images q.destination).right.valid
    have eq := Input.limbsAt held r rfl valid (fun p h => q.rightOwned p (areas.2.1 ▸ h))
    change readLimbs entry.mem (entry.readReg64 .x1) = readLimbs s.mem (entry.readReg64 .x1) at eq
    rw [eq, rhs]
    exact challengeBound rfl
  let c := admitMul kind base root signature s entry q.pc q.sp q.live q.modulus q.output view
    movedStack movedDestination movedImages q.align bound
  have cCPU : c.cpu = entry := rfl
  have resultOwn : ∀ p, (scopeAt (mulBase base) c.cpu).exclusive p → scope.exclusive p := by
    intro p hp
    rw [cCPU] at hp
    exact q.resultOwned p (areas.2.2.2 ▸ hp)
  have sharedOwn : ∀ p, (scopeAt (mulBase base) c.cpu).protected p → scope.protected p := by
    intro p hp
    rcases hp with (text | left | right | pool) | own
    · exact q.owned.text .multiply p ((textRegion_eq base .multiply (by intro h; cases h)) ▸ text)
    · rw [cCPU] at left
      exact q.leftOwned p (areas.1 ▸ left)
    · rw [cCPU] at right
      exact q.rightOwned p (areas.2.1 ▸ right)
    · rw [cCPU] at pool
      exact q.owned.pool p (poolRegion_eq base ▸ (areas.2.2.1 ▸ pool))
    · exact .inr (resultOwn p own)
  obtain ⟨out, tail, run, cost, arithmetic, frame, _, native⟩ :=
    ProductNative.scheduled c sharedOwn resultOwn env (tick + front.length)
  have args := setup kind.slot base signature s entry q.pc q.modulus q.output view
  refine ⟨out, front ++ tail, c, ?_, ?_, arithmetic.returns.trans (cCPU.symm ▸ args.2.2.2.2.2.2.2),
    cCPU.symm ▸ args.2.1, cCPU.symm ▸ args.2.2.2.2.2.2.1, arithmetic, ?_, cCPU.symm ▸ view, cCPU.symm ▸ held,
    tail, congrArg (· ++ tail) trace, native⟩
  · intro fpcr
    exact (Schedule.ofLocal frontRun frontAccess fpcr).append (cCPU ▸ run fpcr)
  · rw [List.length_append, count]
    omega
  · intro p hp outside
    exact (frame p hp (fun h => outside (areas.2.2.2 ▸ (cCPU ▸ h)))).trans
      ((cCPU.symm ▸ held p hp).symm)

#print axioms stage


set_option maxRecDepth 12000 in
set_option maxHeartbeats 2400000 in
theorem stage_pair {kind : Product} {base rootL rootR signatureL signatureR scopeL scopeR} {s t : State}
    (left : Input kind.slot base rootL signatureL scopeL s) (right : Input kind.slot base rootR signatureR scopeR t)
    (sameStack : s.sp = t.sp) (sameSignature : signatureL = signatureR)
    (leftBound : kind = .challenge → (readLimbs s.mem (s.sp + 288#64)).value < Crypto.Ed25519.ScalarAdd.order)
    (rightBound : kind = .challenge → (readLimbs t.mem (t.sp + 288#64)).value < Crypto.Ed25519.ScalarAdd.order)
    (envL : BorrowEnvironment scopeL (fun _ => True)) (envR : BorrowEnvironment scopeR (fun _ => True))
    (tick : Nat) :
    ∃ outL outR events, ∃ a b : Invocation (mulBase base),
      (∀ fpcr, Schedule envL tick ⟨s, fpcr⟩ events ⟨outL, fpcr⟩) ∧
      (∀ fpcr, Schedule envR tick ⟨t, fpcr⟩ events ⟨outR, fpcr⟩) ∧
      events.length ≤ (stageSetup kind.slot.stage).length + 225 ∧
      outL.pc = base + BitVec.ofNat 64 (stageSite kind.slot.stage + 4) ∧
      outR.pc = base + BitVec.ofNat 64 (stageSite kind.slot.stage + 4) ∧
      Result a outL ∧ Result b outR ∧
      CPUProjection a.cpu = CPUProjection (childEntry kind.slot.stage s) ∧
      CPUProjection b.cpu = CPUProjection (childEntry kind.slot.stage t) ∧
      SameCellsOn scopeL.protected s.mem a.cpu.mem ∧ SameCellsOn scopeR.protected t.mem b.cpu.mem ∧
      (∀ p, scopeL.protected p → ¬(resultArea kind.slot rootL signatureL).Contains p →
        outL.mem.cells p = s.mem.cells p) ∧
      (∀ p, scopeR.protected p → ¬(resultArea kind.slot rootR signatureR).Contains p →
        outR.mem.cells p = t.mem.cells p) := by
  obtain ⟨outL, eventsL, a, runL, cap, pcL, _, _, valueL, frameL, viewL, cellsL, tailL, traceL, replayL⟩ :=
    stage left leftBound envL tick
  obtain ⟨outR, eventsR, b, runR, _, pcR, _, _, valueR, frameR, viewR, cellsR, tailR, traceR, replayR⟩ :=
    stage right rightBound envR tick
  have args := publicArguments left right sameStack sameSignature viewL viewR
  have tails := Crypto.Ed25519.ScalarMul.ARM64.publicTrace replayL replayR args
  have matched : eventsL = eventsR := by rw [traceL, traceR, tails, sameStack]
  exact ⟨outL, outR, eventsL, a, b, runL, matched.symm ▸ runR, cap, pcL, pcR, valueL, valueR,
    viewL, viewR, cellsL, cellsR, frameL, frameR⟩

#print axioms stage_pair

end Product

namespace Addition

open Crypto.Ed25519.ScalarAdd.ARM64.Standard (Invocation Result scopeAt)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2200000 in
theorem stage {base root signature scope} {s : State}
    (q : Input .add base root signature scope s)
    (leftBound : (readLimbs s.mem (s.sp + 256#64)).value < Crypto.Ed25519.ScalarAdd.order)
    (rightBound : (readLimbs s.mem (s.sp + 128#64)).value < Crypto.Ed25519.ScalarAdd.order)
    (env : BorrowEnvironment scope (fun _ => True)) (tick : Nat) :
    ∃ out events, ∃ c : Invocation 136 (addBase base),
      (∀ fpcr, Schedule env tick ⟨s, fpcr⟩ events ⟨out, fpcr⟩) ∧
      events.length ≤ (stageSetup Slot.add.stage).length + 25 ∧
      out.pc = base + BitVec.ofNat 64 (stageSite Slot.add.stage + 4) ∧
      c.cpu.sp = s.sp ∧ c.cpu.readReg64 .x3 = signature + 32#64 ∧ Result c out ∧
      (∀ p, scope.protected p → ¬(resultArea .add root signature).Contains p →
        out.mem.cells p = s.mem.cells p) ∧
      CPUProjection c.cpu = CPUProjection (childEntry Slot.add.stage s) ∧
      SameCellsOn scope.protected s.mem c.cpu.mem ∧
      ∃ tail, events = dispatchTrace Slot.add.stage base s.sp ++ tail ∧
        Replay (Crypto.Ed25519.ScalarAdd.ARM64.program (addBase base)) c.cpu
          Crypto.Ed25519.ScalarAdd.ARM64.code tail (Crypto.Ed25519.ScalarAdd.ARM64.execute c.cpu) := by
  obtain ⟨entry, front, frontRun, count, view, held, frontAccess, trace⟩ :=
    dispatch_scheduled Slot.add.stage q.pc q.live q.code q.codeOwned env tick
  have args := setup .add base signature s entry q.pc q.modulus q.output view
  have areas := regions .add base root signature s entry q.pc q.sp q.modulus q.output view
  have geometry := geometry q.stack q.images q.destination (slot := .add)
  have movedStack := q.stack.transfer (fun p h => (held p (.inr (q.owned.frame p h))).symm)
  have movedImages := q.images.transfer q.owned held
  have movedDestination := q.destinationAt held
  have lhs : entry.readReg64 .x0 = s.sp + 256#64 := args.2.2.2.1
  have rhs : entry.readReg64 .x1 = s.sp + 128#64 := args.2.2.2.2.1
  have lhsBound : (readLimbs entry.mem (s.sp + 256#64)).value < Crypto.Ed25519.ScalarAdd.order := by
    rw [← lhs]
    let r : Region := ⟨entry.readReg64 .x0, 32⟩
    have valid : r.Valid := Eq.mp (congrArg Region.Valid areas.1.symm) geometry.left.valid
    have eq := Input.limbsAt held r rfl valid (fun p h => q.leftOwned p (areas.1 ▸ h))
    change readLimbs entry.mem (entry.readReg64 .x0) = readLimbs s.mem (entry.readReg64 .x0) at eq
    rwa [eq, lhs]
  have rhsBound : (readLimbs entry.mem (s.sp + 128#64)).value < Crypto.Ed25519.ScalarAdd.order := by
    rw [← rhs]
    let r : Region := ⟨entry.readReg64 .x1, 32⟩
    have valid : r.Valid := Eq.mp (congrArg Region.Valid areas.2.1.symm) geometry.right.valid
    have eq := Input.limbsAt held r rfl valid (fun p h => q.rightOwned p (areas.2.1 ▸ h))
    change readLimbs entry.mem (entry.readReg64 .x1) = readLimbs s.mem (entry.readReg64 .x1) at eq
    rwa [eq, rhs]
  let c := admitAdd base root signature s entry q.pc q.sp q.live q.modulus q.output view
    movedStack movedDestination movedImages q.align lhsBound rhsBound
  have cCPU : c.cpu = entry := rfl
  have resultOwn : ∀ p, (scopeAt 136 (addBase base) c.cpu).exclusive p → scope.exclusive p := by
    intro p hp
    rw [cCPU] at hp
    exact q.resultOwned p (areas.2.2.2 ▸ hp)
  have sharedOwn : ∀ p, (scopeAt 136 (addBase base) c.cpu).protected p → scope.protected p := by
    intro p hp
    rcases hp with (text | left | right | pool) | own
    · exact q.owned.text .addition p ((textRegion_eq base .addition (by intro h; cases h)) ▸ text)
    · rw [cCPU] at left
      exact q.leftOwned p (areas.1 ▸ left)
    · rw [cCPU] at right
      exact q.rightOwned p (areas.2.1 ▸ right)
    · rw [cCPU] at pool
      exact q.owned.pool p (poolRegion_eq base ▸ (areas.2.2.1 ▸ pool))
    · exact .inr (resultOwn p own)
  obtain ⟨out, tail, run, cost, arithmetic, frame, _, native⟩ :=
    AdditionNative.scheduled c sharedOwn resultOwn env (tick + front.length)
  refine ⟨out, front ++ tail, c, ?_, ?_, arithmetic.returns.trans (cCPU.symm ▸ args.2.2.2.2.2.2.2),
    cCPU.symm ▸ args.2.1, cCPU.symm ▸ args.2.2.2.2.2.2.1, arithmetic, ?_, cCPU.symm ▸ view, cCPU.symm ▸ held,
    tail, congrArg (· ++ tail) trace, native⟩
  · intro fpcr
    exact (Schedule.ofLocal frontRun frontAccess fpcr).append (cCPU ▸ run fpcr)
  · rw [List.length_append, count]
    omega
  · intro p hp outside
    exact (frame p hp (fun h => outside (areas.2.2.2 ▸ (cCPU ▸ h)))).trans
      ((cCPU.symm ▸ held p hp).symm)

#print axioms stage


set_option maxRecDepth 12000 in
set_option maxHeartbeats 2400000 in
theorem stage_pair {base rootL rootR signatureL signatureR scopeL scopeR} {s t : State}
    (left : Input Slot.add base rootL signatureL scopeL s) (right : Input Slot.add base rootR signatureR scopeR t)
    (sameStack : s.sp = t.sp) (sameSignature : signatureL = signatureR)
    (nonceL : (readLimbs s.mem (s.sp + 256#64)).value < Crypto.Ed25519.ScalarAdd.order)
    (termL : (readLimbs s.mem (s.sp + 128#64)).value < Crypto.Ed25519.ScalarAdd.order)
    (nonceR : (readLimbs t.mem (t.sp + 256#64)).value < Crypto.Ed25519.ScalarAdd.order)
    (termR : (readLimbs t.mem (t.sp + 128#64)).value < Crypto.Ed25519.ScalarAdd.order)
    (envL : BorrowEnvironment scopeL (fun _ => True)) (envR : BorrowEnvironment scopeR (fun _ => True))
    (tick : Nat) :
    ∃ outL outR events, ∃ a b : Invocation 136 (addBase base),
      (∀ fpcr, Schedule envL tick ⟨s, fpcr⟩ events ⟨outL, fpcr⟩) ∧
      (∀ fpcr, Schedule envR tick ⟨t, fpcr⟩ events ⟨outR, fpcr⟩) ∧
      events.length ≤ (stageSetup Slot.add.stage).length + 25 ∧
      outL.pc = base + BitVec.ofNat 64 (stageSite Slot.add.stage + 4) ∧
      outR.pc = base + BitVec.ofNat 64 (stageSite Slot.add.stage + 4) ∧
      Result a outL ∧ Result b outR ∧
      CPUProjection a.cpu = CPUProjection (childEntry Slot.add.stage s) ∧
      CPUProjection b.cpu = CPUProjection (childEntry Slot.add.stage t) ∧
      SameCellsOn scopeL.protected s.mem a.cpu.mem ∧ SameCellsOn scopeR.protected t.mem b.cpu.mem ∧
      (∀ p, scopeL.protected p → ¬(resultArea Slot.add rootL signatureL).Contains p →
        outL.mem.cells p = s.mem.cells p) ∧
      (∀ p, scopeR.protected p → ¬(resultArea Slot.add rootR signatureR).Contains p →
        outR.mem.cells p = t.mem.cells p) := by
  obtain ⟨outL, eventsL, a, runL, cap, pcL, _, _, valueL, frameL, viewL, cellsL, tailL, traceL, replayL⟩ :=
    stage left nonceL termL envL tick
  obtain ⟨outR, eventsR, b, runR, _, pcR, _, _, valueR, frameR, viewR, cellsR, tailR, traceR, replayR⟩ :=
    stage right nonceR termR envR tick
  have args := publicArguments left right sameStack sameSignature viewL viewR
  have tails := Crypto.Ed25519.ScalarAdd.ARM64.public_trace replayL replayR args
  have matched : eventsL = eventsR := by rw [traceL, traceR, tails, sameStack]
  exact ⟨outL, outR, eventsL, a, b, runL, matched.symm ▸ runR, cap, pcL, pcR, valueL, valueR,
    viewL, viewR, cellsL, cellsR, frameL, frameR⟩

#print axioms stage_pair

end Addition

end Crypto.Ed25519.Sign.ARM64.Scalar
