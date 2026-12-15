import Proofs.Secp256k1PointAffine.X86ProductBounds

namespace Crypto.Secp256k1.PointAffine.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion_slice)
open Crypto.HMACSHA256.X86_64 (release_step releaseFrame)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.Secp256k1.ModPow.X86_64 (checked_access)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.Kzg.FrMul.X86_64 (restore_grants DataPermitted)
open EthLib.Cryptography.Word64 (rawOfNat_val)

set_option maxRecDepth 19000
set_option maxHeartbeats 7500000

attribute [local irreducible] openFrame afterProducts

def readPair (out original : Cpu) : Nat × Nat :=
  ((readLimbs out.mem (outputBuffer original).base).value,
    (readLimbs out.mem ((outputBuffer original).base + 32#64)).value)

def inputValue (s : Cpu) (i : Fin 3) : Nat :=
  (readLimbs s.mem ((inputBuffer s).base + BitVec.ofNat 64 (32 * i.val))).value

def Invocation.inputPoint {base : Val} {a : Authority} {s : Cpu} (c : Invocation base a s) : Point :=
  ⟨ofResidue (inputValue s 0) (c.canonical 0), ofResidue (inputValue s 1) (c.canonical 1),
    ofResidue (inputValue s 2) (c.canonical 2)⟩

structure Result (s t : Cpu) (p : Point) : Prop where
  output : readPair t s = reference p
  success : t.regs.get .rax = 0
  live : t.ms = none
  stack : t.regs.get .rsp = s.regs.get .rsp + 8#64
  returns : t.rip = s.mem.readSize .q (returnBuffer s).base
  registers : ∀ i : Fin 6, t.regs.get (Crypto.X86_64.savedReg i) = s.regs.get (Crypto.X86_64.savedReg i)
  outside : ∀ q, ¬(stackBuffer s).Contains q → ¬(outputBuffer s).Contains q → t.mem.read q = s.mem.read q

private theorem raw_residue (n : Nat) (h : n < prime) : (ofResidue n h).raw.val = n :=
  rawOfNat_val n (h.trans (by decide +kernel))

theorem Invocation.close_grants {base : Val} {a : Authority} {s t : Cpu} (c : Invocation base a s)
    (stack : t.regs.get .rsp = s.regs.get .rsp - 120#64) (live : t.ms = none) : DataGrants a leave t := by
  classical
  rw [show leave = returnCode 96#64 4 from rfl, returnCode]
  refine ⟨⟨[], rfl, by simp⟩, ?_⟩
  rw [release_step _ _ _ live]
  apply restore_grants returnSlots (stackBuffer s).base 312 _ (by exact live)
  · change t.regs.get .rsp + 96#64 = (stackBuffer s).base + BitVec.ofNat 64 312
    rw [stack]
    change s.regs.get .rsp - 120#64 + 96#64 = s.regs.get .rsp - 336#64 + 312#64
    bv_omega
  · decide +kernel
  · decide
  · intro off first aligned extent
    change off + 8 ≤ 344 at extent
    by_cases localFrame : off + 8 ≤ 336
    · exact checked_access false c.stackRead.extent c.stackRead.read off 8 localFrame
    · have atReturn : off = 336 := by omega
      rw [atReturn]
      have equal : (stackBuffer s).base + BitVec.ofNat 64 336 = (returnBuffer s).base :=
        BitVec.sub_add_cancel _ _
      rw [equal]
      simpa using checked_access false c.returns.extent c.returns.read 0 8 (by change 0 + 8 ≤ 8; decide)

def transcript (s powered : Cpu) (child : List Event) : List Event :=
  ((entryEvents s ++ child) ++ allProductEvents powered) ++ parentTrace leave (afterProducts powered)

theorem Invocation.execute {base : Val} {a : Authority} {s : Cpu} (c : Invocation base a s) :
    ∃ (powered : Cpu) (child : Crypto.Secp256k1.ModPow.X86_64.Invocation (powerBase base)),
      LinkedReplay (family base) a s (transcript s powered child.trace) (closeFrame (afterProducts powered)) ∧
      Result s (closeFrame (afterProducts powered)) c.inputPoint ∧ ThroughPower base s powered ∧
      ProductsComplete base a powered (afterProducts powered) ∧ child.cpu = powerEntry s ∧
      Crypto.Secp256k1.ModPow.X86_64.initialExp child.cpu = exponent := by
  obtain ⟨powered, child, powerPath, phase, childCpu, exp⟩ := c.run_power
  have ready := c.product_resources phase powerPath
  have geometry := c.product_geometry phase
  have inverse : value powered .inverse =
      Crypto.P256.ModPow.referenceValue prime (readLimbs s.mem (zArea s).base).value exponent := phase.inverse
  have inv : value powered .inverse < prime := by
    rw [inverse]
    unfold Crypto.P256.ModPow.referenceValue Crypto.P256.ModPow.encodeMont
    exact Nat.mod_lt _ (by decide +kernel)
  obtain ⟨bodyPath, complete⟩ := execute_products phase.pc ready geometry inv phase.rawOne
  let body := afterProducts powered
  have sp : body.regs.get .rsp = s.regs.get .rsp - 120#64 := complete.frame.stack.trans phase.sp
  have retBase : body.regs.get .rsp + 120#64 = (returnBuffer s).base := by rw [sp, BitVec.sub_add_cancel]; rfl
  have callInside : ∀ p, (callFrame powered).Contains p → (stackBuffer s).Contains p := by
    rw [phase.call_frame]
    exact regionSlice_inside _ _ _ c.stackRead.extent (by change 160 + 56 ≤ 336; decide)
  have afterOriginal (p : Val) (safeStack : ¬(stackBuffer s).Contains p) (safeOut : ¬(outputBuffer s).Contains p) :
      body.mem.read p = s.mem.read p := by
    have out (op : Operand) (hit : outputOperand op) (d : op ≠ .decoded) : ¬(slotRegion powered op).Contains p := by
      rw [phase.slots]
      exact fun reached => safeOut (output_inside c hit d p reached)
    have dec : ¬(slotRegion powered .decoded).Contains p := by
      rw [phase.slots]
      exact fun hit => safeStack (regionSlice_inside _ _ _ c.stackRead.extent (by change 280 + 32 ≤ 336; decide) p hit)
    exact (complete.outside p (fun inside => safeStack (callInside p inside)) dec (out .outputX trivial (by intro e; cases e))
      (out .outputY trivial (by intro e; cases e))).trans (phase.outside p safeStack)
  have ret : body.mem.readSize .q (body.regs.get .rsp + 120#64) = s.mem.readSize .q (returnBuffer s).base := by
    rw [retBase]
    have same := read_word_agree c.returns.extent (fun p inside =>
      afterOriginal p (fun frame => c.stackReturn p ⟨frame, inside⟩) (fun output => c.outputReturn p ⟨output, inside⟩))
      0 (by change 0 + 8 ≤ 8; decide)
    simpa using same
  have retCanon : X86.canonical (body.mem.readSize .q (body.regs.get .rsp + 120#64)) = true := ret.symm ▸ c.returnCanonical
  have savedBaseEq : (savedArea s).base = savedBase s := by
    unfold savedArea stackBuffer savedBase
    rw [stackRegion_slice _ _ _ _ (by decide)]
  have saveAddr : body.regs.get .rsp + 96#64 = (savedArea s).base := by
    rw [savedBaseEq, sp]
    unfold savedBase
    bv_omega
  have saveFit : (savedArea s).Valid :=
    regionSlice_valid _ _ _ c.stackRead.extent (by change 312 + 24 ≤ 336; decide)
  have saves (p : Val) (inside : (savedArea s).Contains p) : body.mem.read p = (openFrame s).mem.read p := by
    have stack := regionSlice_inside _ _ _ c.stackRead.extent (by change 312 + 24 ≤ 336; decide) p inside
    have noFrame : ¬(callFrame powered).Contains p := by
      rw [phase.call_frame]
      exact fun overlap => regionSlices_disjoint (stackBuffer s) 160 56 312 24 c.stackRead.extent
        (by decide) (by change 312 + 24 ≤ 336; decide) p ⟨overlap, inside⟩
    have noOut (op : Operand) (hit : outputOperand op) (d : op ≠ .decoded) : ¬(slotRegion powered op).Contains p := by
      rw [phase.slots]
      exact fun overlap => c.stackOutput p ⟨stack, output_inside c hit d p overlap⟩
    have noDecoded : ¬(slotRegion powered .decoded).Contains p := by
      rw [phase.slots]
      exact fun overlap => regionSlices_disjoint (stackBuffer s) 280 32 312 24 c.stackRead.extent
        (by decide) (by change 312 + 24 ≤ 336; decide) p ⟨overlap, inside⟩
    exact (complete.outside p noFrame noDecoded (noOut .outputX trivial (by intro e; cases e)) (noOut .outputY trivial (by intro e; cases e))).trans (phase.saves p inside)
  have closed := close_frame_effect body complete.live retCanon
  have loaded := bodyPath.keeps_code (ready.access .parent) (ready.images .parent)
  obtain ⟨_, ending⟩ := path_replay frame_checked.2.2.2.2 complete.pc loaded
    ⟨(ready.access .parent).code, (ready.access .parent).separate⟩
    (c.close_grants sp complete.live) (closed.live.trans complete.live)
  obtain ⟨readX, readY⟩ := c.coordinates_before_products phase
  have x : value powered .x = inputValue s 0 := by simpa [inputValue] using readX
  have y : value powered .y = inputValue s 1 := readY
  have z : (readLimbs s.mem (zArea s).base).value = inputValue s 2 := rfl
  have full := (powerPath.append bodyPath).append (parent_linked ending)
  rw [parent_trace_exact ending] at full
  refine ⟨powered, child, full, ⟨?_, closed.status.trans complete.success, closed.live.trans complete.live, ?_, closed.pc.trans ret, ?_, ?_⟩,
    phase, complete, childCpu, exp⟩
  · have xa : slotAddress body .outputX = (outputBuffer s).base := complete.frame.address .outputX |>.trans phase.output
    have ya : slotAddress body .outputY = (outputBuffer s).base + 32#64 := by
      rw [complete.frame.address]
      unfold slotAddress outputBuffer
      rw [phase.output]
    have arithmetic := scheduled_reference c.inputPoint
    dsimp [Invocation.inputPoint] at arithmetic
    simp only [raw_residue] at arithmetic
    unfold readPair
    rw [closed.memory]
    rw [← ya, ← xa]
    change (value body .outputX, value body .outputY) = _
    rw [complete.x, complete.y, x, y, inverse, z]
    exact arithmetic
  · rw [closed.stack, sp]; bv_omega
  · intro i
    have low (j : Fin 3) : (closeFrame body).regs.get (savedReg j) = s.regs.get (savedReg j) := by
      rw [closed.registers, saveAddr]
      have within : 8 * (2 - j.val) + 8 ≤ (savedArea s).bytes := by change _ ≤ 24; omega
      rw [read_word_agree saveFit saves _ within, savedBaseEq, (open_frame_effect s c.live).memory]
      exact frame_saved_word s j
    fin_cases i
    · exact low 0
    · exact low 1
    · exact closed.r12.trans (complete.frame.r12.trans phase.r12)
    · exact closed.r13.trans (complete.frame.r13.trans phase.r13)
    · exact closed.r14.trans (complete.frame.r14.trans phase.r14)
    · exact low 2
  · intro p hs ho
    rw [closed.memory]
    exact afterOriginal p hs ho

end Crypto.Secp256k1.PointAffine.X86_64
