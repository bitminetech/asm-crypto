import Proofs.P256ECDH.RISCVAffineInvocation

namespace Crypto.P256.ECDH.RISCV64

open Crypto.P256.PublicKey (orderWords valid)

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.Baseline (Region)
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.P256.PointLoad (read_word_on read_limbs_on)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint disjoint_subsets stackRegion_aligned)
open Crypto.Poly1305.RISCV64 (aligned_add)

set_option maxRecDepth 19500
set_option maxHeartbeats 1200000

private theorem unit_encoded :
    (EthLib.Cryptography.Secp256r1.Montgomery.ofFin 1).raw.val = Crypto.P256.ModPow.encodeMont PointAffine.prime 1 := by decide +kernel

theorem affine_child_invocation {base : Addr} {s t : CPU} {p : PointMul.Point} {events : List (List Access)}
    [Prefix s] (c : Invocation base s) (yes : valid (inputValue s) = true) (front : Replay (imagesAt base) s events t)
    (result : PointMul.RISCV64.Result (mulEntered s) t p)
    (fetchPadding : ∀ r : PointAffine.RISCV64.PowerImage,
      s.mem.canExec (codeRegion base (.affine (.leaf r))).base (codeRegion base (.affine (.leaf r))).bytes = true) :
    PointAffine.RISCV64.Invocation (affineBase base) (affineEntered t) := by
  let next := affineEntered t
  let main := affineBase base
  have pc := mul_return_pc c yes result
  have e := enter_affine pc
  have path := front.append (affine_call_replay c front pc)
  have mulInv := mul_child_invocation c yes
  obtain ⟨fr, inputArea, outputArea⟩ := affine_regions c yes result
  obtain ⟨modArea, expArea⟩ := affine_tables base
  have frFit : 608 + 384 ≤ (frame s).bytes := by change 992 ≤ 1392; decide
  have frAlign : (regionSlice (frame s) 608 384).base.toNat % 8 = 0 :=
    aligned_add _ _ c.frame_aligned (by decide : (608#64).toNat % 8 = 0)
  have inFit : 1120 + 96 ≤ (frame s).bytes := by change 1216 ≤ 1392; decide
  have inAlign : (regionSlice (frame s) 1120 96).base.toNat % 8 = 0 :=
    aligned_add _ _ c.frame_aligned (by decide : (1120#64).toNat % 8 = 0)
  have outFit : 1216 + 64 ≤ (frame s).bytes := by change 1280 ≤ 1392; decide
  have outAlign : (regionSlice (frame s) 1216 64).base.toNat % 8 = 0 :=
    aligned_add _ _ c.frame_aligned (by decide : (1216#64).toNat % 8 = 0)
  have modFit : 0 + 72 ≤ (constants base).bytes := by change 72 ≤ 336; decide
  have expFit : 304 + 32 ≤ (constants base).bytes := by change 336 ≤ 336; decide
  have modBase : (PointAffine.RISCV64.modulusTable main).base = (constants base).base := by
    rw [modArea]
    change (constants base).base + 0#64 = _
    rw [BitVec.add_zero]
  have expBase : (PointAffine.RISCV64.exponentTable main).base = (constants base).base + 304#64 := by
    rw [expArea]
    rfl
  have sp : next.reg 2#5 = (mulEntered s).reg 2#5 := e.stack.trans result.stack
  have live (q : Addr) (present : (constants base).Contains q) : next.mem.cells q = s.mem.cells q := by
    change (affineEntered t).mem.cells q = _
    rw [show (affineEntered t).mem = t.mem from e.memory]
    exact mul_return_outside c yes result q (fun hit => c.frameTable q ⟨hit, present⟩)
  have literal (off : Nat) (inside : off + 32 ≤ 336) :
      readLimbs next.mem ((constants base).base + BitVec.ofNat 64 off) =
        Crypto.P256.ModAdd.ARM64.readLimbs s.mem ((constants base).base + BitVec.ofNat 64 off) :=
    read_limbs_on c.tableRead.valid live off inside
  have prime := literal 0 (by decide)
  change readLimbs next.mem ((constants base).base + 0#64) =
    Crypto.P256.ModAdd.ARM64.readLimbs s.mem ((constants base).base + 0#64) at prime
  rw [BitVec.add_zero] at prime
  have inverse := read_word_on c.tableRead.valid live 32 (by change 40 ≤ 336; decide)
  have mayRead (r : Region) (aligned : r.base.toNat % 8 = 0) (grants : Crypto.P256.PointLoad.ARM64.Readable next.mem r) :
      Crypto.P256.ModPow.RISCV64.Readable next.mem r := ⟨grants.valid, aligned, grants.read⟩
  have mayWrite (r : Region) (aligned : r.base.toNat % 8 = 0) (grants : Crypto.P256.PointLoad.ARM64.Writable next.mem r) :
      Crypto.P256.ModPow.RISCV64.Writable next.mem r := ⟨grants.valid, aligned, grants.write⟩
  refine
    { pc := e.pc
      stackAvailable := ?_
      stackAligned := ?_
      returnAligned := ?_
      input := by rw [inputArea]; exact mayRead _ inAlign (replay_read_slice path c.memoryRead 1120 96 inFit)
      output := by rw [outputArea]; exact mayWrite _ outAlign (replay_write_slice path c.memoryWrite 1216 64 outFit)
      outputRead := by rw [outputArea]; exact mayRead _ outAlign (replay_read_slice path c.memoryRead 1216 64 outFit)
      stackRead := by rw [fr]; exact mayRead _ frAlign (replay_read_slice path c.memoryRead 608 384 frFit)
      stackWrite := by rw [fr]; exact mayWrite _ frAlign (replay_write_slice path c.memoryWrite 608 384 frFit)
      table := ?_
      exp := ?_
      stackInput := ?_
      stackOutput := ?_
      stackTable := ?_
      stackExponent := ?_
      outputTable := ?_
      outputExponent := ?_
      orderedReads := ?_
      code := Loaded.restrict_affine (path.keeps_code c.loaded)
      wrapperExec := path.keeps_exec (c.executable (.affine .wrapper))
      codeExtent := fun r => c.codeExtent (.affine (.leaf r))
      codeAligned := fun r => (path.keeps_exec (c.executable (.affine (.leaf r)))).align
      codeExec := ?_
      primeWord := by rw [modBase]; exact (congrArg Crypto.P256.ModAdd.Words.value prime).trans c.primeLiteral
      inverseWord := by rw [modBase]; exact (congrArg BitVec.toNat inverse).trans c.inverseLiteral
      oneWord := ?_
      exponentWord := ?_
      canonical := affine_canonical c yes result }
  · change 384 ≤ (next.reg 2#5).toNat
    rw [sp]
    exact Nat.le_trans (by decide : 384 ≤ 992) mulInv.stackAvailable
  · change (next.reg 2#5).toNat % 16 = 0
    rw [sp]
    exact mulInv.stackAligned
  · change ((affineEntered t).reg 1#5).toNat % 2 = 0
    rw [show (affineEntered t).reg 1#5 = base + 468#64 from e.link]
    have even : base.toNat % 2 = 0 := (c.executable .main).align
    rw [BitVec.toNat_add]
    change (base.toNat + 468) % 2 ^ 64 % 2 = 0
    omega
  · have atMod : (regionSlice (constants base) 0 72).base.toNat % 8 = 0 := by
      change ((constants base).base + 0#64).toNat % 8 = 0
      rw [BitVec.add_zero]
      exact c.tableAligned
    rw [modArea]
    exact mayRead _ atMod (replay_read_slice path c.tableRead 0 72 modFit)
  · have atExp : (regionSlice (constants base) 304 32).base.toNat % 8 = 0 :=
      aligned_add _ _ c.tableAligned (by decide : (304#64).toNat % 8 = 0)
    rw [expArea]
    exact mayRead _ atExp (replay_read_slice path c.tableRead 304 32 expFit)
  · rw [fr, inputArea]; exact regionSlices_disjoint _ _ _ _ _ c.memoryRead.valid (by decide) inFit
  · rw [fr, outputArea]; exact regionSlices_disjoint _ _ _ _ _ c.memoryRead.valid (by decide) outFit
  · rw [fr, modArea]
    exact disjoint_subsets c.frameTable (regionSlice_inside _ _ _ c.memoryRead.valid frFit)
      (regionSlice_inside _ _ _ c.tableRead.valid modFit)
  · rw [fr, expArea]
    exact disjoint_subsets c.frameTable (regionSlice_inside _ _ _ c.memoryRead.valid frFit)
      (regionSlice_inside _ _ _ c.tableRead.valid expFit)
  · rw [outputArea, modArea]
    exact disjoint_subsets c.frameTable (regionSlice_inside _ _ _ c.memoryRead.valid outFit)
      (regionSlice_inside _ _ _ c.tableRead.valid modFit)
  · rw [outputArea, expArea]
    exact disjoint_subsets c.frameTable (regionSlice_inside _ _ _ c.memoryRead.valid outFit)
      (regionSlice_inside _ _ _ c.tableRead.valid expFit)
  · rw [outputArea, inputArea]
    have aside := regionSlices_disjoint (frame s) 1120 96 1216 64 c.memoryRead.valid (by decide) outFit
    intro q hit
    exact aside q ⟨regionSlice_inside _ _ _ (Crypto.HMACSHA256.regionSlice_valid _ _ _ c.memoryRead.valid inFit)
      (by change 64 ≤ 96; decide) _ hit.2,
      regionSlice_inside _ _ _ (Crypto.HMACSHA256.regionSlice_valid _ _ _ c.memoryRead.valid outFit)
        (by change 32 ≤ 64; decide) _ hit.1⟩
  · intro r
    let text := codeRegion base (.affine (.leaf r))
    have aligned := (c.executable (.affine (.leaf r))).align
    have grant : (Access.fetch text.base text.bytes).permitted s.mem = true :=
      Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr aligned, fetchPadding r⟩
    exact (Bool.and_eq_true_iff.mp (path.keeps_access _ grant)).2
  · rw [modBase]
    exact (congrArg Crypto.P256.ModAdd.Words.value (literal 40 (by decide))).trans (c.unitLiteral.trans unit_encoded)
  · rw [expBase]
    exact (congrArg Crypto.P256.ModAdd.Words.value (literal 304 (by decide))).trans c.exponentLiteral

end Crypto.P256.ECDH.RISCV64
