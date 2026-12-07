import Proofs.P256PointAffine.ARMProductBounds

namespace Crypto.P256.PointAffine.ARM64

open Arm64 (State)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (InstructionObservation caller_region_contains_offset caller_region_read)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside stackRegion_slice stackRegion_aligned)
open Crypto.HMACSHA256.ARM64 (frameMem read64_eq_of_cells savedRegister writeWords_word decodedEvents)
open Crypto.Poly1305.ARM64 (callerLeave)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.ModMul (referenceValue)
open EthLib.Cryptography.Word64 (rawOfNat_val)

set_option maxRecDepth 19000
set_option maxHeartbeats 7500000

def readPair (out original : State) : Nat × Nat :=
  ((readLimbs out.mem (outputBuffer original).base).value,
    (readLimbs out.mem ((outputBuffer original).base + 32#64)).value)

structure Result (s t : State) (p : Point) : Prop where
  output : readPair t s = reference p
  live : t.status = .Running
  stack : t.sp = s.sp
  returns : t.pc = s.readReg64 .lr
  registers : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  outside : ∀ q, ¬(stackBuffer s).Contains q → ¬(outputBuffer s).Contains q → t.mem.cells q = s.mem.cells q

def inputValue (s : State) (i : Fin 3) : Nat :=
  (readLimbs s.mem ((inputBuffer s).base + BitVec.ofNat 64 (32 * i.val))).value

def Invocation.inputPoint {base : BitVec 64} {s : State} (c : Invocation base s) : Point :=
  ⟨ofResidue (inputValue s 0) (c.canonical 0),
    ofResidue (inputValue s 1) (c.canonical 1), ofResidue (inputValue s 2) (c.canonical 2)⟩

private theorem raw_residue (n : Nat) (h : n < prime) : (ofResidue n h).raw.val = n :=
  rawOfNat_val n (h.trans (by decide +kernel))

structure ClosingReady (base : BitVec 64) (initial state : State) : Prop where
  pc : state.pc = base + 160#64
  aligned : ((state.sp + 64#64) &&& 15#64 == 0#64) = true
  reads : ∀ i : Fin 12, state.mem.canRead (state.sp + 64#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  link : state.mem.read64 (state.sp + 72#64) = initial.readReg64 .lr

def transcript (s powered : State) (child : List InstructionObservation) : List InstructionObservation :=
  ((entryEvents s ++ child) ++ allProductEvents powered) ++ decodedEvents (callerLeave 64) (afterProducts powered)

theorem Invocation.execute {base : BitVec 64} {s : State} (c : Invocation base s) :
    ∃ (powered : State) (child : Crypto.P256.ModPow.ARM64.Invocation (powerBase base)),
      LinkedExecution (imageAt base) s (transcript s powered child.trace) (closeFrame (afterProducts powered)) ∧
      Result s (closeFrame (afterProducts powered)) c.inputPoint ∧ ThroughPower base s powered ∧
      ProductControls base powered ∧ FrameRegisters powered (afterProducts powered) ∧
      child.cpu = powerView base (powerEntry s) ∧
      Crypto.P256.ModPow.ARM64.exponentInput child.cpu = PointAffine.exponent ∧
      ClosingReady base s (afterProducts powered) := by
  obtain ⟨powered, child, prefixPath, phase, cpuEq, expEq⟩ := c.run_power
  have ready := c.product_resources phase prefixPath
  have geometry := c.product_geometry phase
  obtain ⟨readX, readY⟩ := c.coordinates_before_products phase
  have x : value powered .x = inputValue s 0 := by simpa [inputValue] using readX
  have y : value powered .y = inputValue s 1 := readY
  have z : (readLimbs s.mem (zArea s).base).value = inputValue s 2 := rfl
  have inv : value powered .inverse < prime := by
    rw [phase.inverse]
    unfold Crypto.P256.ModPow.referenceValue Crypto.P256.ModPow.encodeMont
    apply Nat.mod_lt
    decide +kernel
  obtain ⟨products, result⟩ := execute_products phase.pc ready geometry
    (x.symm ▸ c.canonical 0) (y.symm ▸ c.canonical 1) inv phase.rawOne
  let body := afterProducts powered
  have frameSP : body.sp = s.sp - 160#64 := result.frame.stack.trans phase.sp
  have savedAddr : (savedArea s).base = body.sp + 64#64 := by
    rw [frameSP]
    unfold savedArea stackBuffer
    rw [stackRegion_slice _ _ _ _ (by decide)]
    change s.sp - 96#64 = s.sp - 160#64 + 64#64
    bv_omega
  have savesAlign : (s.sp - 96#64).toNat % 16 = 0 := stackRegion_aligned s.sp 96 c.stackAlignment (by decide) (by have := c.stackAvailable; omega)
  have saveBase : (savedArea s).base = s.sp - 96#64 := by
    unfold savedArea stackBuffer
    rw [stackRegion_slice _ _ _ _ (by decide)]
  have aligned : ((body.sp + 64#64) &&& 15#64 == 0#64) = true := by
    rw [← savedAddr, saveBase, Crypto.P256.ModPow.ARM64.mask_aligned _ savesAlign]
    rfl
  have saveFit := regionSlice_valid (stackBuffer s) 224 96 c.stackRead.valid (by change 224 + 96 ≤ 320; decide)
  have stackGranted := retains_readable (prefixPath.append products) (stackBuffer s) c.stackRead
  have within := regionSlice_inside (stackBuffer s) 224 96 c.stackRead.valid (by change 224 + 96 ≤ 320; decide)
  have perms (i : Fin 12) : body.mem.canRead (body.sp + 64#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [← savedAddr]
    exact caller_region_read _ _ saveFit (fun p hit => stackGranted.read p (within p hit)) _ _ (by
      have := i.isLt
      change 8 * i.val + 8 ≤ 96
      omega)
  have saved (p : BitVec 64) (hit : (savedArea s).Contains p) :
      body.mem.cells p = (openFrame s).mem.cells p := by
    have stack := within p hit
    have outside (op : Operand) (dst : outputOperand op) : ¬(slotRegion powered op).Contains p := by
      rw [phase.coordinates]
      intro inside
      exact c.stackOutput p ⟨stack, output_inside c dst _ inside⟩
    exact (result.outside p (outside .outputX trivial) (outside .outputY trivial)).trans (phase.saved p hit)
  have openedMemory : (openFrame s).mem = frameMem s 96#64 := by
    obtain ⟨_, opened, _, _⟩ := c.enter_power
    exact opened.memory
  have savedValue (i : Fin 12) : body.mem.read64 (body.sp + 64#64 + BitVec.ofNat 64 (8 * i.val)) =
      s.readReg64 (savedRegister i.val) := by
    rw [← savedAddr]
    have agrees : body.mem.read64 ((savedArea s).base + BitVec.ofNat 64 (8 * i.val)) =
        (openFrame s).mem.read64 ((savedArea s).base + BitVec.ofNat 64 (8 * i.val)) := by
      apply read64_eq_of_cells
      intro j
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact saved _ (caller_region_contains_offset _ saveFit _ (by
        have := i.isLt
        have := j.isLt
        change 8 * i.val + j.val < 96
        omega))
    rw [agrees, openedMemory, saveBase]
    exact writeWords_word _ _ _ 12 i.val i.isLt (by decide)
  obtain ⟨ending, close, closed, _, endTrace⟩ := close_frame body result.pc
    (products.keeps_code (ready.loaded .wrapper)) result.live aligned perms
  have retValue : body.mem.read64 (body.sp + 72#64) = s.readReg64 .lr := by
    simpa [BitVec.add_assoc] using savedValue 1
  have linked := (prefixPath.append products).append close
  rw [endTrace] at linked
  refine ⟨powered, child, linked, ⟨?_, closed.status, ?_, ?_, ?_, ?_⟩, phase, result.control, result.frame, cpuEq, expEq, ⟨result.pc, aligned, perms, retValue⟩⟩
  · have xa : slotAddress body .outputX = (outputBuffer s).base :=
      (result.frame.address .outputX).trans phase.output
    have ya : slotAddress body .outputY = (outputBuffer s).base + 32#64 := by
      rw [result.frame.address]
      unfold slotAddress outputBuffer
      rw [phase.output]
    have arithmetic := scheduled_reference c.inputPoint
    dsimp [Invocation.inputPoint] at arithmetic
    simp only [raw_residue] at arithmetic
    unfold readPair
    rw [closed.memory]
    rw [← ya, ← xa]
    change (value body .outputX, value body .outputY) = _
    rw [result.x, result.y, x, y, phase.inverse, z]
    exact arithmetic
  · rw [closed.stack, frameSP, BitVec.sub_add_cancel]
  · exact closed.pc.trans retValue
  · intro i
    rw [closed.registers]
    exact savedValue i
  · intro p outsideStack outsideOutput
    rw [closed.memory]
    have outside (op : Operand) (dst : outputOperand op) : ¬(slotRegion powered op).Contains p := by
      rw [phase.coordinates]
      exact fun inside => outsideOutput (output_inside c dst p inside)
    exact (result.outside p (outside .outputX trivial) (outside .outputY trivial)).trans (phase.outside p outsideStack)

end Crypto.P256.PointAffine.ARM64
