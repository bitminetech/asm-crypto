import Proofs.Secp256k1PointAffine.RISCVProductBounds

namespace Crypto.Secp256k1.PointAffine.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg reg_put)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.RISCV64.Linked (Replay fragment_replay)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside regionSlices_disjoint stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (writeWords_word read64_eq_of_cells)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot)
open Crypto.Poly1305.RISCV64 (Op execute scalar dataEvents
  DataGrants data_grants_of_events align_link)
open Crypto.Secp256k1.ModPow.RISCV64 (liftProduct Readable)
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open EthLib.Cryptography.Word64 (rawOfNat_val)

set_option maxRecDepth 19000
set_option maxHeartbeats 7500000

attribute [local irreducible] openFrame afterProducts

def readPair (out original : CPU) : Nat × Nat :=
  ((readLimbs out.mem (outputBuffer original).base).value,
    (readLimbs out.mem ((outputBuffer original).base + 32#64)).value)

def inputValue (s : CPU) (i : Fin 3) : Nat :=
  (readLimbs s.mem ((inputBuffer s).base + BitVec.ofNat 64 (32 * i.val))).value

def Invocation.inputPoint {base : Addr} {s : CPU} (c : Invocation base s) : Point :=
  ⟨ofResidue (inputValue s 0) (c.canonical 0), ofResidue (inputValue s 1) (c.canonical 1),
    ofResidue (inputValue s 2) (c.canonical 2)⟩

structure Result (s t : CPU) (p : Point) : Prop where
  output : readPair t s = reference p
  success : t.reg 10 = 0
  stack : t.reg 2 = s.reg 2
  returns : t.pc = s.reg 1
  registers : ∀ i : Fin 13, t.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  outside : ∀ q, ¬(stackBuffer s).Contains q → ¬(outputBuffer s).Contains q → t.mem.cells q = s.mem.cells q

private theorem raw_residue (n : Nat) (h : n < prime) : (ofResidue n h).raw.val = n :=
  rawOfNat_val n (h.trans (by decide +kernel))

private theorem close_events (s : CPU) :
    dataEvents (callerLeave 96) s =
      frameSlots.map fun slot => Access.read (s.reg 2#5 + savedOffset 96 slot) .double := by
  have reload (slots : List FrameSlot) (t : CPU) (safe : ∀ slot ∈ slots, slot.register ≠ 2#5) :
      dataEvents ((slots.map (fun slot => scalar (.load .double slot.register 2#5 (savedOffset 96 slot)) 2)) ++
        [scalar (.addi 2#5 2#5 160#64) 2, scalar .ret 2]) t =
        slots.map (fun slot => Access.read (t.reg 2#5 + savedOffset 96 slot) .double) := by
    induction slots generalizing t with
    | nil => rfl
    | cons slot tail ih =>
      let op := scalar (.load .double slot.register 2#5 (savedOffset 96 slot)) 2
      change Access.read (t.reg 2#5 + savedOffset 96 slot) .double ::
        dataEvents ((tail.map (fun slot => scalar (.load .double slot.register 2#5 (savedOffset 96 slot)) 2)) ++
          [scalar (.addi 2#5 2#5 160#64) 2, scalar .ret 2]) (op.step t) = _
      rw [ih _ (fun k present => safe _ (List.mem_cons_of_mem _ present))]
      have sp : (op.step t).reg 2#5 = t.reg 2#5 := by
        change ((t.advance 2).put slot.register _).reg 2#5 = _
        rw [reg_put, if_neg (by decide : (2#5 : Reg) ≠ 0), if_neg (Ne.symm (safe _ List.mem_cons_self))]
        rfl
      rw [sp]
      rfl
  exact reload frameSlots s (by decide +kernel)

theorem Invocation.close_grants {base : Addr} {s t : CPU} (c : Invocation base s)
    (stack : t.reg 2#5 = s.reg 2#5 - 160#64) (h : Readable t.mem (stackBuffer s)) : DataGrants (callerLeave 96) t := by
  apply data_grants_of_events
  rw [close_events]
  intro access present
  obtain ⟨slot, hit, rfl⟩ := List.mem_map.mp present
  have bounded : ∀ slot ∈ frameSlots, slot.index < 7 := by decide +kernel
  have ptr : t.reg 2#5 + savedOffset 96 slot = (stackBuffer s).base + BitVec.ofNat 64 (336 + 8 * slot.index) := by
    rw [stack]
    change _ = s.reg 2#5 - 400#64 + BitVec.ofNat 64 _
    unfold savedOffset
    rw [BitVec.ofNat_add, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc]
    have address : s.reg 2#5 - 160#64 + BitVec.ofNat 64 96 = s.reg 2#5 - 400#64 + BitVec.ofNat 64 336 := by bv_omega
    rw [address]
  rw [ptr]
  exact h.window _ (by omega) (by have := bounded slot hit; change 336 + 8 * slot.index + 8 ≤ 400; omega)

def transcript (s powered : CPU) (child : List (List Access)) : List (List Access) :=
  ((entryEvents s ++ child) ++ allProductEvents powered) ++
    observations ((callerLeave 96).map liftProduct) (afterProducts powered)

theorem Invocation.execute {base : Addr} {s : CPU} (c : Invocation base s) :
    ∃ (powered : CPU) (child : Crypto.Secp256k1.ModPow.RISCV64.Invocation (powerBase base)),
      Replay (imagesAt base) s (transcript s powered child.trace) (closeFrame (afterProducts powered)) ∧
      Result s (closeFrame (afterProducts powered)) c.inputPoint ∧ ThroughPower base s powered ∧
      ProductsComplete base powered (afterProducts powered) ∧ child.cpu = powerView base (powerEntry s) ∧
      Crypto.Secp256k1.ModPow.RISCV64.initialExponent child.cpu = exponent ∧
      (afterProducts powered).mem.read64 ((afterProducts powered).reg 2 + 96#64) = s.reg 1 := by
  obtain ⟨powered, child, power, phase, cpu, exp⟩ := c.run_power
  have ready := c.product_resources phase power
  have geometry := c.product_geometry phase
  obtain ⟨readX, readY⟩ := c.coordinates_before_products phase
  have x : value powered .x = inputValue s 0 := by simpa [inputValue] using readX
  have y : value powered .y = inputValue s 1 := readY
  have z : (readLimbs s.mem (zArea s).base).value = inputValue s 2 := rfl
  have inverse : value powered .inverse =
      Crypto.P256.ModPow.referenceValue prime (readLimbs s.mem (zArea s).base).value exponent := phase.inverse
  have fit : value powered .inverse < prime := by
    rw [inverse]
    unfold Crypto.P256.ModPow.referenceValue Crypto.P256.ModPow.encodeMont
    exact Nat.mod_lt _ (by decide +kernel)
  obtain ⟨products, result⟩ := execute_products phase.pc ready geometry
    (x.symm ▸ c.canonical 0) (y.symm ▸ c.canonical 1) fit phase.rawOne
  let body := afterProducts powered
  have sp : body.reg 2 = s.reg 2 - 160#64 := result.frame.stack.trans phase.sp
  have saveBase : (savedArea s).base = savedBase s := by
    unfold savedArea stackBuffer savedBase
    rw [stackRegion_slice _ _ _ _ (by decide)]
    rfl
  have saveAddr : body.reg 2 + 96#64 = (savedArea s).base := by
    rw [saveBase, sp]
    change s.reg 2 - 160#64 + 96#64 = s.reg 2 - 64#64
    bv_omega
  have saveFit : (savedArea s).Valid :=
    regionSlice_valid _ _ _ c.stackRead.extent (by change 336 + 56 ≤ 400; decide)
  have within := regionSlice_inside (stackBuffer s) 336 56 c.stackRead.extent (by change 336 + 56 ≤ 400; decide)
  have calledInside : ∀ p, (callFrame powered).Contains p → (stackBuffer s).Contains p := by
    rw [phase.call_frame]
    exact regionSlice_inside _ _ _ c.stackRead.extent (by change 208 + 32 ≤ 400; decide)
  have saved (p : Addr) (hit : (savedArea s).Contains p) :
      body.mem.cells p = (openFrame s).mem.cells p := by
    have noFrame : ¬(callFrame powered).Contains p := by
      rw [phase.call_frame]
      exact fun overlap => regionSlices_disjoint (stackBuffer s) 208 32 336 56 c.stackRead.extent
        (by decide) (by change 336 + 56 ≤ 400; decide) p ⟨overlap, hit⟩
    have noOut (op : Operand) (dst : outputOperand op) (d : op ≠ .decoded) : ¬(slotRegion powered op).Contains p := by
      rw [phase.slots]
      exact fun overlap => c.stackOutput p ⟨within p hit, output_inside c dst d p overlap⟩
    have noDecoded : ¬(slotRegion powered .decoded).Contains p := by
      rw [phase.slots]
      exact fun overlap => regionSlices_disjoint (stackBuffer s) 304 32 336 56 c.stackRead.extent
        (by decide) (by change 336 + 56 ≤ 400; decide) p ⟨overlap, hit⟩
    exact (result.outside p noFrame noDecoded (noOut .outputX trivial (by intro e; cases e)) (noOut .outputY trivial (by intro e; cases e))).trans (phase.saved p hit)
  have savedValue (i : Fin 7) :
      body.mem.read64 (body.reg 2 + BitVec.ofNat 64 (96 + 8 * i.val)) = s.reg (frameSlot i.val).register := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, saveAddr]
    have remains := Crypto.P256.PointLoad.read_word_on saveFit saved (8 * i.val) (by
      have := i.isLt
      change 8 * i.val + 8 ≤ 56
      omega)
    rw [remains, saveBase, (open_frame_effect s).memory]
    exact writeWords_word _ _ _ 7 i.val i.isLt (by decide)
  have ret : body.mem.read64 (body.reg 2 + 96#64) = s.reg 1 := by simpa using savedValue 0
  have closed := close_frame_effect body
  have stackGranted := retain_read (power.append products) c.stackRead
  have grants := c.close_grants (show body.reg 2#5 = s.reg 2#5 - 160#64 from sp) stackGranted
  have code := (frame_checked (base := base)).2.2.2.2
  rw [show leave = callerLeave 96 from rfl] at code
  have last := fragment_replay code result.pc
    (products.keeps_code ready.images) (products.keeps_exec (ready.exec .wrapper)) (native_lift_grants _ _ grants)
  rw [native_lift_execute] at last
  refine ⟨powered, child, (power.append products).append last, ⟨?_, closed.status.trans result.success, ?_, ?_, ?_, ?_⟩, phase, result, cpu, exp, ret⟩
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
    rw [result.x, result.y, x, y, inverse, z]
    exact arithmetic
  · rw [closed.stack, sp, BitVec.sub_add_cancel]
  · rw [closed.pc, ret]
    exact align_link _ c.returnAligned
  · intro i
    have low (j : Fin 7) := (closed.registers j).trans (savedValue j)
    fin_cases i
    · exact low 0
    · exact low 1
    · exact low 2
    · exact low 3
    · exact low 4
    · exact low 5
    · exact low 6
    · exact closed.r22.trans (result.frame.r22.trans phase.r22)
    · exact closed.r23.trans (result.frame.r23.trans phase.r23)
    · exact closed.r24.trans (result.frame.r24.trans phase.r24)
    · exact closed.r25.trans (result.frame.r25.trans phase.r25)
    · exact closed.r26.trans (result.frame.r26.trans phase.r26)
    · exact closed.r27.trans (result.frame.r27.trans phase.r27)

  · intro p hs ho
    rw [closed.memory]
    have noOut (op : Operand) (dst : outputOperand op) (d : op ≠ .decoded) : ¬(slotRegion powered op).Contains p := by
      rw [phase.slots]
      exact fun overlap => ho (output_inside c dst d p overlap)
    have dec : ¬(slotRegion powered .decoded).Contains p := by
      rw [phase.slots]
      exact fun hit => hs (regionSlice_inside _ _ _ c.stackRead.extent (by change 304 + 32 ≤ 400; decide) p hit)
    exact (result.outside p (fun reached => hs (calledInside p reached)) dec (noOut .outputX trivial (by intro e; cases e))
      (noOut .outputY trivial (by intro e; cases e))).trans (phase.outside p hs)

end Crypto.Secp256k1.PointAffine.RISCV64
