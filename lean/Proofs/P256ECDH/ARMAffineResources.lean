import Proofs.P256ECDH.ARMAffineInvocation

namespace Crypto.P256.ECDH.ARM64

open Crypto.P256.PublicKey (valid)

open Arm64
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint disjoint_subsets
  frame_base_end stackRegion_aligned stackRegion)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Poly1305.RISCV64 (aligned_add)

set_option maxRecDepth 25000
set_option maxHeartbeats 2200000

theorem run_keeps_rights {base : BitVec 64} {s t : State} {trace : List InstructionObservation}
    (path : LinkedExecution (imagesAt base) s trace t) : PreservedRights s t :=
  ⟨fun p n right => Crypto.BlsFp2SignBit.ARM64.keeps_readable path p n right,
   fun p n right => (Crypto.BlsFp2SignBit.ARM64.keeps_writable path p n).trans right⟩

private theorem unit_encoded :
    (EthLib.Cryptography.Secp256r1.Montgomery.ofFin 1).raw.val = Crypto.P256.ModPow.encodeMont PointAffine.prime 1 := by decide +kernel

theorem affine_child_invocation {base : BitVec 64} {s t : State} {k : Nat} {p : PointMul.Point}
    {events : List InstructionObservation} [Prefix s] (c : Entry base s) (lit : TableValues base s) (placement : Placement base s)
    (yes : valid (inputValue s) = true) (prior : LinkedExecution (imagesAt base) s events t)
    (result : PointMul.ARM64.Result (mulEntered s) t k p) :
    PointAffine.ARM64.Invocation (affineBase base) (affineEntered t) := by
  let u := affineEntered t
  have e := Child.affine.prepared (mul_return_pc c yes result)
  have path := prior.append (affine_call_replay c yes prior result)
  have rights := run_keeps_rights path
  obtain ⟨fr, ins, dst⟩ := affine_regions c yes result
  obtain ⟨table, exponent⟩ := affine_tables base
  have sPtr : u.sp = s.sp - 384#64 := e.stack.trans (mul_return_stack c yes result)
  have capacity : 384 ≤ s.sp.toNat := Nat.le_trans (by decide) placement.stackAvailable
  have firstAlignment : s.sp.toNat % 16 = 0 := by
    have sp := congrArg BitVec.toNat (beq_iff_eq.mp c.aligned)
    change (s.sp &&& 15#64).toNat = 0 at sp
    rw [BitVec.toNat_and, show (15#64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at sp
    exact sp
  have a16 : u.sp.toNat % 16 = 0 := by
    rw [sPtr]
    exact stackRegion_aligned _ 384 firstAlignment (by decide) capacity
  have a8 : u.sp.toNat % 8 = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (by decide : 8 ∣ 16) (Nat.dvd_of_mod_eq_zero a16))
  have frFit : 608 + 320 ≤ (frame s).bytes := by change 928 ≤ 1312; decide
  have inFit : 1056 + 96 ≤ (frame s).bytes := by change 1152 ≤ 1312; decide
  have outFit : 1152 + 64 ≤ (frame s).bytes := by change 1216 ≤ 1312; decide
  have mdFit : 0 + 72 ≤ (constants base).bytes := by change 72 ≤ 336; decide
  have exFit : 304 + 32 ≤ (constants base).bytes := by change 336 ≤ 336; decide
  have tbase : (PointAffine.ARM64.modulusTable (affineBase base)).base = (constants base).base := by
    rw [table]
    change (constants base).base + 0#64 = _
    rw [BitVec.add_zero]
  have ebase : (PointAffine.ARM64.exponentTable (affineBase base)).base = (constants base).base + 304#64 := by
    rw [exponent]; rfl
  have keep (q : BitVec 64) (inTable : (constants base).Contains q) : u.mem.cells q = s.mem.cells q := by
    change (affineEntered t).mem.cells q = _
    rw [show (affineEntered t).mem = t.mem from e.memory]
    exact mul_return_outside c yes result q (fun near => c.frameTable q ⟨near, inTable⟩)
  have limbs (off : Nat) (fits : off + 32 ≤ 336) :
    readLimbs u.mem ((constants base).base + BitVec.ofNat 64 off) =
      readLimbs s.mem ((constants base).base + BitVec.ofNat 64 off) :=
    read_limbs_on c.table.valid keep off fits
  have prime := limbs 0 (by decide)
  change readLimbs u.mem ((constants base).base + 0#64) = readLimbs s.mem ((constants base).base + 0#64) at prime
  rw [BitVec.add_zero] at prime
  have inverse := read_word_on c.table.valid keep 32 (by change 40 ≤ 336; decide)
  refine
    { start := e.pc
      live := e.live.trans result.live
      stackAvailable := ?_
      stackAlignment := a16
      returnAlignment := ?_
      inputAlignment := ?_
      outputAlignment := ?_
      constantsAlignment := by rw [tbase]; exact placement.tableAligned
      exponentAlignment := by rw [ebase]; exact aligned_add _ _ placement.tableAligned (by decide)
      input := by rw [ins]; exact read_slice rights c.frameRead 1056 96 inFit
      output := by rw [dst]; exact write_slice rights c.frameWrite 1152 64 outFit
      resultReadable := by rw [dst]; exact read_slice rights c.frameRead 1152 64 outFit
      stackRead := by rw [fr]; exact read_slice rights c.frameRead 608 320 frFit
      stackWrite := by rw [fr]; exact write_slice rights c.frameWrite 608 320 frFit
      table := by rw [table]; exact read_slice rights c.table 0 72 mdFit
      exponent := by rw [exponent]; exact read_slice rights c.table 304 32 exFit
      stackInput := by rw [fr, ins]; exact regionSlices_disjoint _ _ _ _ _ c.frameRead.valid (by decide) inFit
      stackOutput := by rw [fr, dst]; exact regionSlices_disjoint _ _ _ _ _ c.frameRead.valid (by decide) outFit
      stackTable := ?_
      stackExponent := ?_
      outputTable := ?_
      outputExponent := ?_
      orderedReads := ?_
      powerCodeValid := placement.powerValid
      multiplyCodeValid := placement.productValid
      stackPowerCode := ?_
      stackMultiplyCode := ?_
      loaded := fun r => path.keeps_code (c.loaded (.affine r))
      primeWord := by rw [tbase]; exact (congrArg Crypto.P256.ModAdd.Words.value prime).trans lit.prime
      inverseWord := by rw [tbase]; exact (congrArg BitVec.toNat inverse).trans lit.inverse
      oneWord := by rw [tbase]; exact (congrArg Crypto.P256.ModAdd.Words.value (limbs 40 (by decide))).trans (lit.unit.trans unit_encoded)
      exponentWord := by rw [ebase]; exact (congrArg Crypto.P256.ModAdd.Words.value (limbs 304 (by decide))).trans lit.exponent
      canonical := affine_canonical c yes result }
  · have bound := frame_base_end s.sp 384 capacity
    change (s.sp - 384#64).toNat + 384 = s.sp.toNat at bound
    rw [sPtr]; have := placement.stackAvailable; omega
  · have link : u.readReg64 .lr = base + 176#64 := e.link
    rw [link, BitVec.toNat_add]
    have := placement.textAligned
    change (base.toNat + 176) % 2 ^ 64 % 4 = 0
    omega
  · change (u.readReg64 .x1).toNat % 8 = 0
    have first : u.readReg64 .x1 = t.sp + 128#64 := e.first
    rw [first, ← e.stack]
    exact aligned_add _ _ a8 (by decide)
  · change (u.readReg64 .x0).toNat % 8 = 0
    have out : u.readReg64 .x0 = t.sp + 224#64 := e.output
    rw [out, ← e.stack]
    exact aligned_add _ _ a8 (by decide)
  · rw [fr, table]
    exact disjoint_subsets c.frameTable (regionSlice_inside _ _ _ c.frameRead.valid frFit)
      (regionSlice_inside _ _ _ c.table.valid mdFit)
  · rw [fr, exponent]
    exact disjoint_subsets c.frameTable (regionSlice_inside _ _ _ c.frameRead.valid frFit)
      (regionSlice_inside _ _ _ c.table.valid exFit)
  · rw [dst, table]
    exact disjoint_subsets c.frameTable (regionSlice_inside _ _ _ c.frameRead.valid outFit)
      (regionSlice_inside _ _ _ c.table.valid mdFit)
  · rw [dst, exponent]
    exact disjoint_subsets c.frameTable (regionSlice_inside _ _ _ c.frameRead.valid outFit)
      (regionSlice_inside _ _ _ c.table.valid exFit)
  · rw [ins, dst]
    have apart := regionSlices_disjoint (frame s) 1056 96 1152 64 c.frameRead.valid (by decide) outFit
    intro q hit
    exact apart q ⟨regionSlice_inside _ _ _ (regionSlice_valid _ _ _ c.frameRead.valid inFit)
      (by change 64 ≤ 96; decide) _ hit.2,
      regionSlice_inside _ _ _ (regionSlice_valid _ _ _ c.frameRead.valid outFit)
      (by change 32 ≤ 64; decide) _ hit.1⟩
  · rw [fr]
    exact disjoint_subsets placement.framePower (regionSlice_inside _ _ _ c.frameRead.valid frFit) (fun _ h => h)
  · rw [fr]
    exact disjoint_subsets placement.frameProduct (regionSlice_inside _ _ _ c.frameRead.valid frFit) (fun _ h => h)

end Crypto.P256.ECDH.ARM64
