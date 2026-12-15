import Proofs.Secp256k1PublicKey.ARMChildReplay
import Proofs.Secp256k1PointMul.ARMResult
import Proofs.Secp256k1PointAffine.Arithmetic

namespace Crypto.Secp256k1.PublicKey.ARM64

open Arm64
open Crypto.Baseline (Region)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets stackRegion)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.P256.PointLoad.ARM64 (Readable Writable)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

set_option maxRecDepth 26000
set_option maxHeartbeats 2100000

structure TableValues (base : BitVec 64) (s : State) : Prop where
  prime : (readLimbs s.mem (constants base).base).value = PointAdd.prime
  inverse : (s.mem.read64 ((constants base).base + 32#64)).toNat = 0xd838091dd2253531
  unit : (readLimbs s.mem ((constants base).base + 40#64)).value = generator.z.raw.val
  x : (readLimbs s.mem ((constants base).base + 208#64)).value = generator.x.raw.val
  y : (readLimbs s.mem ((constants base).base + 240#64)).value = generator.y.raw.val
  coefficient : (readLimbs s.mem ((constants base).base + 272#64)).value = PointAdd.coefficient.raw.val
  exponent : (readLimbs s.mem ((constants base).base + 336#64)).value = PointAffine.exponent

theorem read_slice {s t : State} {r : Region} (p : PreservedRights s t) (r0 : Readable s.mem r)
    (off n : Nat) (fits : off + n ≤ r.bytes) : Readable t.mem (regionSlice r off n) := by
  refine ⟨regionSlice_valid _ _ _ r0.valid fits, ?_⟩
  intro q has
  exact p.read q 1 (r0.read q (regionSlice_inside _ _ _ r0.valid fits q has))

theorem write_slice {s t : State} {r : Region} (p : PreservedRights s t) (r0 : Writable s.mem r)
    (off n : Nat) (fits : off + n ≤ r.bytes) : Writable t.mem (regionSlice r off n) := by
  refine ⟨regionSlice_valid _ _ _ r0.valid fits, ?_⟩
  intro q has
  exact p.write q 1 (r0.write q (regionSlice_inside _ _ _ r0.valid fits q has))

theorem child_regions {base : BitVec 64} {s : State} (c : Entry base s) (yes : valid (inputValue s) = true) :
    PointMul.ARM64.callerStack (mulEntered s) = regionSlice (frame s) 0 928 ∧
    PointMul.ARM64.scalarBuffer (mulEntered s) = regionSlice (frame s) 928 32 ∧
    PointMul.ARM64.inputBuffer (mulEntered s) = regionSlice (frame s) 960 96 ∧
    PointMul.ARM64.outputBuffer (mulEntered s) = regionSlice (frame s) 1056 96 := by
  have e := enter_mul c yes
  have prep := prepare_mul c yes
  constructor
  · unfold PointMul.ARM64.callerStack frame regionSlice stackRegion
    rw [e.stack, prep.stack, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    apply congrArg (fun z => (⟨z, 928⟩ : Region))
    bv_omega
  · have scalar := local_address prep.stack 0
    change (mulPrepared s).sp + 0#64 = (frame s).base + 928#64 at scalar
    exact ⟨congrArg (fun z => (⟨z, 32⟩ : Region)) (e.first.trans scalar),
      congrArg (fun z => (⟨z, 96⟩ : Region)) ((e.generator rfl).trans (local_address prep.stack 32)),
      congrArg (fun z => (⟨z, 96⟩ : Region)) (e.output.trans (local_address prep.stack 128))⟩

theorem mul_table (base : BitVec 64) :
    PointMul.ARM64.constants (mulBase base) = regionSlice (constants base) 0 304 := by
  unfold PointMul.ARM64.constants mulBase constants regionSlice
  simp only [PublicKeyImage.ARM64.mulTarget, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.add_assoc]
  rfl

theorem mul_child_invocation {base : BitVec 64} {s : State} (c : Entry base s) (literals : TableValues base s)
    (yes : valid (inputValue s) = true) : PointMul.ARM64.Invocation (mulBase base) (mulEntered s) := by
  have e := enter_mul c yes
  have prep := prepare_mul c yes
  have memory := prepared_memory c yes
  have path := mul_call_replay c yes
  obtain ⟨fr, key, gen, dst⟩ := child_regions c yes
  have table := mul_table base
  have sp := e.stack.trans prep.stack
  have rights : PreservedRights s (mulEntered s) := by
    constructor
    · intro p n permitted; rw [e.memory]; exact prep.rights.read p n permitted
    · intro p n permitted; rw [e.memory]; exact prep.rights.write p n permitted
  have tabBase : (PointMul.ARM64.constants (mulBase base)).base = (constants base).base := by
    rw [table]
    change (constants base).base + 0#64 = _
    rw [BitVec.add_zero]
  have held q (inside : (constants base).Contains q) : (mulEntered s).mem.cells q = s.mem.cells q := by
    rw [e.memory]
    exact memory.outside q (fun near => c.frameTable q ⟨near, inside⟩)
  have lit (off : Nat) (fits : off + 32 ≤ 368) :
      readLimbs (mulEntered s).mem ((constants base).base + BitVec.ofNat 64 off) =
        readLimbs s.mem ((constants base).base + BitVec.ofNat 64 off) :=
    read_limbs_on c.table.valid held off fits
  have prime := lit 0 (by decide)
  change readLimbs (mulEntered s).mem ((constants base).base + 0#64) =
    readLimbs s.mem ((constants base).base + 0#64) at prime
  rw [BitVec.add_zero] at prime
  have inverse := read_word_on c.table.valid held 32 (by change 40 ≤ 368; decide)
  have frFit : 0 + 928 ≤ (frame s).bytes := by change 928 ≤ 1312; decide
  have kFit : 928 + 32 ≤ (frame s).bytes := by change 960 ≤ 1312; decide
  have gFit : 960 + 96 ≤ (frame s).bytes := by change 1056 ≤ 1312; decide
  have oFit : 1056 + 96 ≤ (frame s).bytes := by change 1152 ≤ 1312; decide
  have tabFit : 0 + 304 ≤ (constants base).bytes := by change 304 ≤ 368; decide
  have aligned (p : BitVec 64) (h : p &&& 15#64 = 0#64) :
      (p - 1312#64 + 960#64).toNat % 8 = 0 ∧
      (p - 1312#64 + 928#64).toNat % 8 = 0 ∧
      (p - 1312#64 + 1056#64).toNat % 8 = 0 := by
    have hp : p.toNat % 16 = 0 := by
      have e := congrArg BitVec.toNat h
      simp only [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_zero] at e
      exact (Nat.and_two_pow_sub_one_eq_mod p.toNat 4).symm.trans e
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  obtain ⟨ai, ak, ao⟩ := aligned s.sp (beq_iff_eq.mp c.aligned)
  refine
    { pc := e.pc
      inputAligned := by rw [gen]; exact ai
      scalarAligned := by rw [key]; exact ak
      outputAligned := by rw [dst]; exact ao
      separate := by rw [dst, gen]; exact fun p h => regionSlices_disjoint _ 960 96 1056 96 c.frameRead.valid (by decide) oFit p h.symm
      separateScalar := by rw [dst, key]; exact fun p h => regionSlices_disjoint _ 928 32 1056 96 c.frameRead.valid (by decide) oFit p h.symm
      live := e.live.trans prep.live
      aligned := ?_
      input := by rw [gen]; exact read_slice rights c.frameRead 960 96 gFit
      scalar := by rw [key]; exact read_slice rights c.frameRead 928 32 kFit
      output := by rw [dst]; exact write_slice rights c.frameWrite 1056 96 oFit
      stackRead := by rw [fr]; exact read_slice rights c.frameRead 0 928 frFit
      stackWrite := by rw [fr]; exact write_slice rights c.frameWrite 0 928 frFit
      table := by rw [table]; exact read_slice rights c.table 0 304 tabFit
      stackInput := by rw [fr, gen]; exact regionSlices_disjoint _ _ _ _ _ c.frameRead.valid (by decide) gFit
      stackScalar := by rw [fr, key]; exact regionSlices_disjoint _ _ _ _ _ c.frameRead.valid (by decide) kFit
      stackOutput := by rw [fr, dst]; exact regionSlices_disjoint _ _ _ _ _ c.frameRead.valid (by decide) oFit
      stackTable := ?_
      outputTable := ?_
      loaded := fun r => path.keeps_code (c.loaded (.multiply r))
      primeWord := by rw [tabBase]; exact (congrArg Crypto.P256.ModAdd.Words.value prime).trans literals.prime
      inverseWord := by rw [tabBase]; exact (congrArg BitVec.toNat inverse).trans literals.inverse
      oneWord := ?_
      coefficientWord := by rw [tabBase]; exact (congrArg Crypto.P256.ModAdd.Words.value (lit 272 (by decide))).trans literals.coefficient }
  · change ((mulEntered s).sp &&& 15#64 == 0#64) = true
    rw [sp]
    exact beq_iff_eq.mpr (Crypto.BlsFpFromBytes64.ARM64.aligned_sub _ _ (beq_iff_eq.mp c.aligned) (by decide))
  · rw [fr, table]
    exact disjoint_subsets c.frameTable (regionSlice_inside _ _ _ c.frameRead.valid frFit)
      (regionSlice_inside _ _ _ c.table.valid tabFit)
  · rw [dst, table]
    exact disjoint_subsets c.frameTable (regionSlice_inside _ _ _ c.frameRead.valid oFit)
      (regionSlice_inside _ _ _ c.table.valid tabFit)
  · rw [tabBase]
    exact (congrArg Crypto.P256.ModAdd.Words.value (lit 40 (by decide))).trans literals.unit

theorem mul_uses_arguments {base : BitVec 64} {s : State} (c : Entry base s) (literals : TableValues base s)
    (yes : valid (inputValue s) = true) :
    (readLimbs (mulEntered s).mem (PointMul.ARM64.scalarBuffer (mulEntered s)).base).value = inputValue s ∧
    PointAdd.ARM64.readPoint (mulEntered s) (PointMul.ARM64.inputBuffer (mulEntered s)).base =
      PointAdd.ARM64.residues generator := by
  have e := enter_mul c yes
  obtain ⟨_, key, gen, _⟩ := child_regions c yes
  obtain ⟨scalar, x, y, z⟩ := prepared_limbs c yes
  constructor
  · rw [key, e.memory]
    change (readLimbs (mulPrepared s).mem (local32 s 0).base).value = _
    rw [scalar]
    exact (congrArg Crypto.P256.ModAdd.Words.value (native_gate c).scalar).trans (enter_native c).value
  · rw [gen]
    unfold PointAdd.ARM64.readPoint PointAdd.ARM64.residues
    rw [e.memory]
    have offset (n : Nat) :
        (local32 s 32).base + BitVec.ofNat 64 n = (local32 s (32 + n)).base := by
      change (frame s).base + 960#64 + BitVec.ofNat 64 n = (frame s).base + BitVec.ofNat 64 (928 + (32 + n))
      rw [show 928 + (32 + n) = 960 + n by omega, BitVec.ofNat_add, BitVec.add_assoc]
    change PointAdd.Point.mk (readLimbs (mulPrepared s).mem (local32 s 32).base).value
      (readLimbs (mulPrepared s).mem ((local32 s 32).base + 32#64)).value
      (readLimbs (mulPrepared s).mem ((local32 s 32).base + 64#64)).value = _
    rw [show (local32 s 32).base + 32#64 = (local32 s 64).base from offset 32]
    rw [show (local32 s 32).base + 64#64 = (local32 s 96).base from offset 64]
    rw [x, y, z, literals.x, literals.y, literals.unit]

theorem run_mul {base : BitVec 64} {s : State} (c : Entry base s) (lit : TableValues base s)
    (yes : valid (inputValue s) = true) :
    ∃ t events, LinkedExecution (imagesAt base) (mulEntered s) events t ∧
      PointMul.ARM64.Result (mulEntered s) t (inputValue s) generator ∧ events.length ≤ 4460354 := by
  obtain ⟨key, point⟩ := mul_uses_arguments c lit yes
  obtain ⟨t, events, path, result, bound, _⟩ := (mul_child_invocation c lit yes).execute generator point
  rw [key] at result
  exact ⟨t, events, embed_mul path, result, bound⟩

end Crypto.Secp256k1.PublicKey.ARM64
