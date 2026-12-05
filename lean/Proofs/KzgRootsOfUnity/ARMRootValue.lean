import Proofs.KzgRootsOfUnity.ARMSetup

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.ARM64

open Arm64
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved decoded_register_frame)
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (frameMem)
open Crypto.Kzg.FrPow (ExponentWords)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

structure RootValue (base : Word) (s t : State) (order : Nat) : Prop where
  path : ∃ events, events.length ≤ 276 + Crypto.Kzg.FrPow.ARM64.stepBound ∧
    LinkedExecution (imageAt base) s events t
  pc : t.pc = base + 0x90#64
  stack : t.sp = locals s
  outPointer : t.readReg64 .x19 = s.readReg64 .x0
  orderReg : t.readReg64 .x20 = BitVec.ofNat 64 order
  live : t.status = .Running
  value : (readLimbs t.mem (locals s + 32#64)).value = encodeValue (root order)
  saves : ∀ p, (savedRegisters s).Contains p → t.mem.cells p = (frameMem s 96).cells p

theorem power_args_effect (s : State) :
    let t := powerCallState s
    t.sp = s.sp ∧ t.readReg64 .x0 = s.sp + 32#64 ∧ t.readReg64 .x1 = s.sp + 32#64 ∧
    t.readReg64 .x2 = s.sp ∧ t.readReg64 .x19 = s.readReg64 .x19 ∧ t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.mem = s.mem ∧ t.status = s.status := by
  simp (config := {decide := true}) [powerCallState, powerArgs, powerCall, Crypto.Poly1305.ARM64.call_state,
    State.readReg64, State.readReg, State.writeReg64, State.writeReg, State.setPC,
    RegFile.read, RegFile.write, Reg.x0, Reg.x1, Reg.x2, Reg.x19, Reg.x20, Reg.lr]

structure RootPhase (base : Word) (s out : State) (order : Nat) : Prop where
  args : Crypto.Kzg.FrInverse.ARM64.PowerInputs (powerAnchor base) (powerCallState s)
    (ExponentWords.ofNat (exponent order))
  link : (powerCallState s).readReg64 .lr = base + 0x90#64
  finish : out = Crypto.Kzg.FrPow.ARM64.powerSerial (ExponentWords.ofNat (exponent order)) (powerCallState s)

set_option maxRecDepth 8192 in
theorem root_value {base : Word} {s generatorState : State} {k : Nat} (call : Invocation base s (2 ^ k))
    (prepared : SetupFacts base s generatorState k) : ∃ t, RootValue base s t (2 ^ k) ∧ RootPhase base generatorState t (2 ^ k) := by
  obtain ⟨initial, initialCount, front⟩ := prepared.path
  obtain ⟨branch, pc, link⟩ := power_site prepared.pc
    (front.keeps_code (call.loaded .roots (.inl rfl))) prepared.live
  let entry := powerCallState generatorState
  let e := ExponentWords.ofNat (exponent (2 ^ k))
  obtain ⟨sp, dest, source, table, output, order, mem, live⟩ := power_args_effect generatorState
  have localStack : entry.sp = locals s := sp.trans prepared.stack
  have localOutput : entry.readReg64 .x0 = locals s + 32#64 := by rw [dest, prepared.stack]
  have localSource : entry.readReg64 .x1 = locals s + 32#64 := by rw [source, prepared.stack]
  have expSource : entry.readReg64 .x2 = locals s := table.trans prepared.stack
  have expWords (i : Nat) (fits : i < 4) : entry.mem.read64 (locals s + BitVec.ofNat 64 (8 * i)) = e.word i := by
    rw [mem]
    exact prepared.exponentValue ⟨i, fits⟩
  have value : (readLimbs entry.mem (locals s + 32#64)).value = encodeValue generator := by
    rw [mem]
    exact prepared.generatorValue
  have path := front.append branch
  have input := power_invocation call path (⟨localStack, localOutput, localSource, expSource, expWords, value⟩ :
    PowerArgs s entry e) pc (live.trans prepared.live)
  have generatorValue : (readLimbs entry.mem (entry.readReg64 .x1)).value = encodeValue generator := by
    rw [localSource]
    exact value
  have fits : e.value < 2 ^ 256 := exponent_fits _
  obtain ⟨_, computed⟩ := pow_from_generator input generatorValue fits
  obtain ⟨powEvents, powLen, powPath, _⟩ := Crypto.Kzg.FrPow.ARM64.power_paired input input fits rfl rfl rfl rfl rfl
  let t := Crypto.Kzg.FrPow.ARM64.powerSerial e entry
  have reachOutput : t.readReg64 .x19 = s.readReg64 .x0 :=
    (computed.saved 2).trans (output.trans prepared.outPointer)
  have reachOrder : t.readReg64 .x20 = BitVec.ofNat 64 (2 ^ k) :=
    (computed.saved 3).trans (order.trans prepared.orderReg)
  refine ⟨t, ⟨⟨_, ?_, path.append (lift_power powPath)⟩, computed.pc.trans link,
    computed.sp.trans localStack, reachOutput, reachOrder, computed.status, ?_, ?_⟩, ⟨input, link, rfl⟩⟩
  · have beforeCount : (powerCallTrace generatorState).length = 4 := by
      simp only [powerCallTrace, List.length_append, List.length_singleton,
        Crypto.HMACSHA256.ARM64.decodedEvents_length]
      rfl
    simp only [List.length_append, beforeCount]
    omega
  · rw [← localOutput]
    exact computed.value
  · intro p member
    have notStack : ¬(Crypto.Kzg.FrInverse.ARM64.localArea entry).Contains p := by
      intro inside
      have region : Crypto.Kzg.FrInverse.ARM64.localArea entry = regionSlice (frameArea s) 0 160 := by
        rw [lower_power_area]
        change (⟨entry.sp - 160#64, 160⟩ : Region) = _
        rw [localStack]
        rfl
      rw [region] at inside
      exact regionSlices_disjoint _ _ _ _ _ call.frameValid (by change 0 + 160 ≤ 224; decide)
        (by change 224 + 96 ≤ 320; decide) p ⟨inside, member⟩
    have notOutput : ¬(Crypto.Kzg.FrInverse.ARM64.outputArea entry).Contains p := by
      intro inside
      have region : Crypto.Kzg.FrInverse.ARM64.outputArea entry = regionSlice (frameArea s) 192 32 := by
        rw [scratch_argument, Crypto.Kzg.FrInverse.ARM64.outputArea, localOutput]
      rw [region] at inside
      exact regionSlices_disjoint _ _ _ _ _ call.frameValid (by change 192 + 32 ≤ 224; decide)
        (by change 224 + 96 ≤ 320; decide) p ⟨inside, member⟩
    exact (computed.frame p notStack notOutput).trans ((congrArg (fun m : Memory => m.cells p) mem).trans
      (prepared.saves p member))

end Crypto.Kzg.RootsOfUnity.ARM64
