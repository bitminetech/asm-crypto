import Proofs.Ed25519Sign.ARM64HashMemory
import Proofs.Ed25519PointEncode.ARM64FPCR

namespace Crypto.Ed25519.Sign.ARM64.Encode

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Reference.SHA512Block (Word)
open Crypto.HMACSHA256 (regionSlice stackRegion_slice stackRegion_valid regionSlice_valid
  regionSlice_inside regionSlices_disjoint)
open Crypto.Ed25519
open Crypto.Ed25519.PointEncode.ARM64 (Invocation encoderRegion powerRegion multiplyRegion freezeRegion exponentRegion
  inputRegion outputRegion stackRegion pointAt readFootprint)
open EthLib.Base.ByteOrder (toLE)

inductive Slot
  | publicKey
  | nonce

def Slot.stage : Slot → Stage
  | .publicKey => .publicEncode
  | .nonce => .nonceEncode

def Slot.output : Slot → Nat
  | .publicKey => 96
  | .nonce => 64

def childBase (base : Word) := base + 3680#64

theorem setup (slot : Slot) (base : Word) (s entry : State)
    (pc : s.pc = base + BitVec.ofNat 64 (stageStart slot.stage))
    (project : CPUProjection entry = CPUProjection (childEntry slot.stage s)) :
    entry.pc = childBase base ∧ entry.sp = s.sp ∧ entry.status = s.status ∧
    entry.readReg64 .x0 = s.sp + 352#64 ∧ entry.readReg64 .x1 = s.sp + BitVec.ofNat 64 slot.output ∧
    entry.readReg64 .lr = base + BitVec.ofNat 64 (stageSite slot.stage + 4) := by
  have pcEq := congrArg State.pc project
  have spEq := congrArg State.sp project
  have statusEq := congrArg State.status project
  have reg (r : Reg) : entry.readReg64 r = (childEntry slot.stage s).readReg64 r := by
    simpa only [projection_read64] using congrArg (fun st : State => st.readReg64 r) project
  have input := reg .x0
  have output := reg .x1
  have link := reg .lr
  simp only [projection_pc, projection_sp, projection_status] at pcEq spEq statusEq
  cases slot <;>
    simp only [Slot.stage, Slot.output, stageStart, stageSite] at pc pcEq spEq statusEq input output link ⊢ <;>
    simp (config := {decide := true}) [childBase, childEntry, callDelta, stageSite, stageSetup, stageStart,
      stageTarget, runDecoded, Crypto.Ed25519.PublicKey.ARM64.linkedBranch,
      execInstWithSvc, evalAddSub, State.readReg64, State.readReg, State.writeReg64, State.writeReg,
      State.advancePC, State.setPC, RegFile.read, RegFile.write, addWithCarry64_add, pc, BitVec.add_assoc,
      Crypto.Ed25519.Sign.ARM64.add] at pcEq spEq statusEq input output link ⊢ <;>
    exact ⟨pcEq, spEq, statusEq, input, output, link⟩

set_option maxRecDepth 12000 in
theorem regions (slot : Slot) (base root : Word) (s entry : State)
    (pc : s.pc = base + BitVec.ofNat 64 (stageStart slot.stage)) (sp : s.sp = root - 576#64)
    (project : CPUProjection entry = CPUProjection (childEntry slot.stage s)) :
    stackRegion entry = regionSlice (localFrame root) 768 448 ∧
    inputRegion entry = regionSlice (localFrame root) (1216 + 352) 128 ∧
    outputRegion entry = regionSlice (localFrame root) (1216 + slot.output) 32 := by
  obtain ⟨_, stack, _, input, output, _⟩ := setup slot base s entry pc project
  have frameBase : (regionSlice (localFrame root) 1216 576).base = s.sp := by
    rw [localFrame, stackRegion_slice _ _ _ _ (by decide), sp]
  refine ⟨?_, ?_, ?_⟩
  · unfold stackRegion
    rw [stack, sp, localFrame, stackRegion_slice _ _ _ _ (by decide), BitVec.sub_sub]
    rfl
  · unfold inputRegion
    rw [input, ← frameBase]
    simp only [regionSlice, BitVec.ofNat_add, BitVec.add_assoc]
  · unfold outputRegion
    rw [output, ← frameBase]
    simp only [regionSlice, BitVec.ofNat_add, BitVec.add_assoc]

def imageBytes (base : Word) (p : Word) : Prop :=
  (encoderRegion (childBase base)).Contains p ∨ (powerRegion (childBase base)).Contains p ∨
  (multiplyRegion (childBase base)).Contains p ∨ (freezeRegion (childBase base)).Contains p ∨
  (exponentRegion (childBase base)).Contains p

structure ChildImages (base root : Word) (m : Arm64.Memory) : Prop where
  encoder : (PointEncode.ARM64.image (childBase base)).CodeLoaded m
  power : (FePow.ARM64.powerProgram (powerRegion (childBase base)).base).CodeLoaded m
  multiply : (FeMul.ARM64.image (multiplyRegion (childBase base)).base).CodeLoaded m
  freeze : (Freeze.ARM64.image (freezeRegion (childBase base)).base).CodeLoaded m
  encoderFits : (encoderRegion (childBase base)).Valid
  powerFits : (powerRegion (childBase base)).Valid
  multiplyFits : (multiplyRegion (childBase base)).Valid
  freezeFits : (freezeRegion (childBase base)).Valid
  exponentFits : (exponentRegion (childBase base)).Valid
  literal : FePow.ARM64.fieldAt { (default : State) with mem := m } (exponentRegion (childBase base)).base =
    toLE 32 (PointEncode.prime - 2)
  literalRead : ∀ p, (exponentRegion (childBase base)).Contains p → m.canRead p 1 = true
  separate : ∀ p, (localFrame root).Contains p → ¬imageBytes base p

set_option maxHeartbeats 2000000 in
def admit (slot : Slot) (base root : Word) (s entry : State)
    (pc : s.pc = base + BitVec.ofNat 64 (stageStart slot.stage)) (sp : s.sp = root - 576#64)
    (live : s.status = .Running) (align : base.toNat % 8 = 0)
    (project : CPUProjection entry = CPUProjection (childEntry slot.stage s))
    (stack : HashStack root entry.mem) (text : ChildImages base root entry.mem)
    (formed : PointEncode.WellFormed (pointAt entry)) : Invocation (childBase base) := by
  have args := setup slot base s entry pc project
  have code := args.1
  have stackPointer := args.2.1
  have running := args.2.2.1
  have input := args.2.2.2.1
  have output := args.2.2.2.2.1
  have link := args.2.2.2.2.2
  have slots := regions slot base root s entry pc sp project
  have scratch := slots.1
  have point := slots.2.1
  have destination := slots.2.2
  have stackEq : entry.sp = root - 576#64 := stackPointer.trans sp
  have stackNat : entry.sp.toNat = root.toNat - 576 := by
    rw [stackEq, BitVec.toNat_sub_of_le (by change 576 ≤ root.toNat; have := stack.space; omega)]
    rfl
  have stackLower := stack.space
  have aligned : entry.sp &&& 15#64 = 0#64 := by
    rw [stackEq]
    exact Crypto.Ed25519.PublicKey.ARM64.subAligned _ 576 (by omega) (by decide) stack.aligned
  have stackMod : entry.sp.toNat % 16 = 0 := by
    have h := congrArg BitVec.toNat aligned
    rw [BitVec.toNat_and] at h
    change entry.sp.toNat &&& (2^4 - 1) = 0 at h
    rwa [Nat.and_two_pow_sub_one_eq_mod] at h
  have frame := stackRegion_valid root 1792 stack.space
  have dstFit : 1216 + slot.output + 32 ≤ 1792 := by cases slot <;> decide
  have inside {p : Word} (hit : (stackRegion entry).Contains p) : (localFrame root).Contains p :=
    regionSlice_inside _ _ _ frame (by decide : 768 + 448 ≤ 1792) p (scratch ▸ hit)
  have outputInside {p : Word} (hit : (outputRegion entry).Contains p) : (localFrame root).Contains p :=
    regionSlice_inside _ _ _ frame dstFit p (destination ▸ hit)
  have classify (p : Word) (h : readFootprint (childBase base) entry p) :
      imageBytes base p ∨ (inputRegion entry).Contains p := by
    unfold imageBytes
    rcases h with a | b | c | d | e | f
    · exact .inl (.inl a)
    · exact .inl (.inr (.inl b))
    · exact .inl (.inr (.inr (.inl c)))
    · exact .inl (.inr (.inr (.inr (.inl d))))
    · exact .inl (.inr (.inr (.inr (.inr e))))
    · exact .inr f
  refine {
    cpu := entry, entry := code, live := running.trans live, encoder := text.encoder, power := text.power,
    multiplier := text.multiply, freeze := text.freeze, encoderFits := text.encoderFits, codeAligned := ?_,
    powerFits := text.powerFits, multiplierFits := text.multiplyFits, freezeFits := text.freezeFits,
    exponentFits := text.exponentFits, inputFits := point.symm ▸ regionSlice_valid _ _ _ frame (by change _ ≤ 1792; decide),
    outputFits := destination.symm ▸ regionSlice_valid _ _ _ frame dstFit,
    stackFits := by rw [stackNat]; omega, inputAligned := ?_, outputAligned := ?_,
    stackAligned := beq_iff_eq.mpr aligned, returnAligned := ?_, inputValid := formed, literal := text.literal,
    inputRead := fun p hit => stack.readable p (regionSlice_inside _ _ _ frame
      (by decide : 1216 + 352 + 128 ≤ 1792) p (point ▸ hit)),
    literalRead := text.literalRead, stackRead := fun p hit => stack.readable p (inside hit),
    stackWrite := fun p hit => stack.writable p (inside hit),
    outputWrite := fun p hit => stack.writable p (outputInside hit),
    stackShared := ?_, outputShared := ?_, stackOutput := ?_ }
  · rw [childBase, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64), Nat.add_mod, align]
    decide
  · change (entry.readReg64 .x0).toNat % 8 = 0
    rw [input, ← stackPointer, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64)]
    change (entry.sp.toNat + 352) % 8 = 0
    omega
  · change (entry.readReg64 .x1).toNat % 8 = 0
    rw [output, ← stackPointer, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64)]
    cases slot <;> simp only [Slot.output, BitVec.toNat_ofNat] <;> omega
  · rw [link, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2 ^ 64), Nat.add_mod]
    have baseMod : base.toNat % 4 = 0 := by omega
    rw [baseMod]
    cases slot <;> decide
  · intro p write read
    rcases classify p read with external | inputHit
    · exact text.separate p (inside write) external
    · rw [scratch] at write
      rw [point] at inputHit
      exact regionSlices_disjoint _ 768 448 (1216 + 352) 128 frame (by decide) (by change _ ≤ 1792; decide) p ⟨write, inputHit⟩
  · intro p write read
    rcases classify p read with external | inputHit
    · exact text.separate p (outputInside write) external
    · rw [destination] at write
      rw [point] at inputHit
      exact regionSlices_disjoint _ (1216 + slot.output) 32 (1216 + 352) 128 frame
        (by cases slot <;> decide) (by change _ ≤ 1792; decide) p ⟨write, inputHit⟩
  · rw [scratch, destination]
    exact regionSlices_disjoint _ 768 448 (1216 + slot.output) 32 frame (by omega) dstFit

#print axioms admit

end Crypto.Ed25519.Sign.ARM64.Encode
