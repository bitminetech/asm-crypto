import Proofs.Secp256k1PointAffine.ARMProductBounds

namespace Crypto.Secp256k1.PointAffine.ARM64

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
  success : t.readReg64 .x0 = 0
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
  pc : state.pc = base + 124#64
  aligned : ((state.sp + 96#64) &&& 15#64 == 0#64) = true
  reads : ∀ i : Fin 6, state.mem.canRead (state.sp + 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  link : state.mem.read64 (state.sp + 104#64) = initial.readReg64 .lr

def transcript (s powered : State) (child : List InstructionObservation) : List InstructionObservation :=
  ((entryEvents s ++ child) ++ allProductEvents powered) ++ decodedEvents leave (afterProducts powered)

theorem Invocation.execute {base : BitVec 64} {s : State} (c : Invocation base s) :
    ∃ (powered : State) (child : Crypto.Secp256k1.ModPow.ARM64.Invocation (powerBase base)),
      LinkedExecution (imageAt base) s (transcript s powered child.trace) (closeFrame (afterProducts powered)) ∧
      Result s (closeFrame (afterProducts powered)) c.inputPoint ∧ ThroughPower base s powered ∧
      ProductControls base powered ∧ FrameRegisters powered (afterProducts powered) ∧
      child.cpu = powerView base (powerEntry s) ∧
      Crypto.Secp256k1.ModPow.ARM64.exponentInput child.cpu = PointAffine.exponent ∧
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
  have frameSP : body.sp = s.sp - 144#64 := result.frame.stack.trans phase.sp
  have savedAddr : (savedArea s).base = body.sp + 96#64 := by
    rw [frameSP]
    unfold savedArea stackBuffer
    rw [stackRegion_slice _ _ _ _ (by decide)]
    change s.sp - 48#64 = s.sp - 144#64 + 96#64
    bv_omega
  have savesAlign : (s.sp - 48#64).toNat % 16 = 0 := stackRegion_aligned s.sp 48 c.stackAlignment (by decide) (by have := c.stackAvailable; omega)
  have saveBase : (savedArea s).base = s.sp - 48#64 := by
    unfold savedArea stackBuffer
    rw [stackRegion_slice _ _ _ _ (by decide)]
  have aligned : ((body.sp + 96#64) &&& 15#64 == 0#64) = true := by
    rw [← savedAddr, saveBase, Crypto.Secp256k1.ModPow.ARM64.mask_aligned _ savesAlign]
    rfl
  have saveFit := regionSlice_valid (stackBuffer s) 288 48 c.stackRead.valid (by change 288 + 48 ≤ 336; decide)
  have stackGranted := retains_readable (prefixPath.append products) (stackBuffer s) c.stackRead
  have within := regionSlice_inside (stackBuffer s) 288 48 c.stackRead.valid (by change 288 + 48 ≤ 336; decide)
  have perms (i : Fin 6) : body.mem.canRead (body.sp + 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [← savedAddr]
    exact caller_region_read _ _ saveFit (fun p hit => stackGranted.read p (within p hit)) _ _ (by
      have := i.isLt
      change 8 * i.val + 8 ≤ 48
      omega)
  have saved (p : BitVec 64) (hit : (savedArea s).Contains p) :
      body.mem.cells p = (openFrame s).mem.cells p := by
    have stack := within p hit
    have outside (op : Operand) (dst : outputOperand op) (w : op ≠ .decoded) : ¬(slotRegion powered op).Contains p := by
      rw [phase.coordinates]
      intro inside
      exact c.stackOutput p ⟨stack, output_inside c dst w _ inside⟩
    have apart : ¬(slotRegion powered .decoded).Contains p := by
      rw [phase.coordinates]
      exact fun here => Crypto.HMACSHA256.regionSlices_disjoint (stackBuffer s) 256 32 288 48 c.stackRead.valid
        (by decide) (by change 288 + 48 ≤ 336; decide) p ⟨here, hit⟩
    exact (result.outside p apart (outside .outputX trivial (by intro eq; cases eq)) (outside .outputY trivial (by intro eq; cases eq))).trans (phase.saved p hit)
  have openedMemory : (openFrame s).mem = Crypto.BlsFp2MulNrStandard.ARM64.savedMemory s := by
    obtain ⟨_, opened, _, _⟩ := c.enter_power
    exact opened.memory
  have savedValue (i : Fin 6) : body.mem.read64 (body.sp + 96#64 + BitVec.ofNat 64 (8 * i.val)) =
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
        change 8 * i.val + j.val < 48
        omega))
    rw [agrees, openedMemory, saveBase]
    exact writeWords_word _ _ _ 6 i.val i.isLt (by decide)
  obtain ⟨ending, close, closed, _, endTrace⟩ := close_frame body result.pc
    (products.keeps_code (ready.loaded .wrapper)) result.live aligned perms
  have retValue : body.mem.read64 (body.sp + 104#64) = s.readReg64 .lr := by
    simpa [BitVec.add_assoc] using savedValue 1
  have linked := (prefixPath.append products).append close
  rw [endTrace] at linked
  refine ⟨powered, child, linked, ⟨?_, closed.success.trans result.success, closed.status, ?_, ?_, ?_, ?_⟩, phase, result.control, result.frame, cpuEq, expEq, ⟨result.pc, aligned, perms, retValue⟩⟩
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
    fin_cases i
    · exact (closed.registers 0).trans (savedValue 0)
    · exact (closed.registers 1).trans (savedValue 1)
    · exact (closed.registers 2).trans (savedValue 2)
    · exact (closed.registers 3).trans (savedValue 3)
    · exact (closed.registers 4).trans (savedValue 4)
    · exact (closed.registers 5).trans (savedValue 5)
    · exact closed.x23.trans (result.frame.x23.trans phase.x23)
    · exact closed.x24.trans (result.frame.x24.trans phase.x24)
    · exact closed.x25.trans (result.frame.x25.trans phase.x25)
    · exact closed.x26.trans (result.frame.x26.trans phase.x26)
    · exact closed.x27.trans (result.frame.x27.trans phase.x27)
    · exact closed.x28.trans (result.frame.x28.trans phase.x28)

  · intro p outsideStack outsideOutput
    rw [closed.memory]
    have outside (op : Operand) (dst : outputOperand op) (w : op ≠ .decoded) : ¬(slotRegion powered op).Contains p := by
      rw [phase.coordinates]
      exact fun inside => outsideOutput (output_inside c dst w p inside)
    have apart : ¬(slotRegion powered .decoded).Contains p := by
      rw [phase.coordinates]
      exact fun here => outsideStack (regionSlice_inside (stackBuffer s) 256 32 c.stackRead.valid
        (by change 256 + 32 ≤ 336; decide) p here)
    exact (result.outside p apart (outside .outputX trivial (by intro eq; cases eq)) (outside .outputY trivial (by intro eq; cases eq))).trans (phase.outside p outsideStack)

end Crypto.Secp256k1.PointAffine.ARM64
