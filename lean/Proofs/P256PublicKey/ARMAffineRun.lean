import Proofs.P256PublicKey.ARMAffineResources
import Proofs.P256PointAffine.ARMWrapperTrace

namespace Crypto.P256.PublicKey.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded InstructionObservation addWithCarry64_add)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open EthLib.Cryptography.Secp256r1 (Montgomery)
open EthLib.Cryptography.Word64 (rawOfNat_val)

set_option maxRecDepth 25000
set_option maxHeartbeats 2600000

theorem Child.keeps_output (c : Child) (s : State) : (c.entered s).readReg64 .x20 = s.readReg64 .x20 := by
  cases c <;> simp (config := {decide := true}) [Child.entered, Child.arguments, Child.jump, Child.target,
    runDecoded, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.writeReg, State.readReg64,
    State.writeReg64, State.advancePC, State.setPC, RegFile.read, RegFile.write, Reg.x20, addWithCarry64_add]

private theorem affine_reference {base : BitVec 64} {s : State} {p : PointMul.Point}
    (c : PointAffine.ARM64.Invocation base s)
    (raw : PointAdd.ARM64.readPoint s (PointAffine.ARM64.inputBuffer s).base = PointAdd.ARM64.residues p) :
    PointAffine.reference c.inputPoint = PointAffine.reference ⟨p.x, p.y, p.z⟩ := by
  let a := (PointAffine.ARM64.inputBuffer s).base
  have x : PointAffine.ARM64.inputValue s 0 = p.x.raw.val := by
    have eq : (readLimbs s.mem a).value = p.x.raw.val := congrArg PointAdd.Point.x raw
    unfold PointAffine.ARM64.inputValue
    change (readLimbs s.mem (a + 0#64)).value = _
    rwa [BitVec.add_zero]
  have y : PointAffine.ARM64.inputValue s 1 = p.y.raw.val := congrArg PointAdd.Point.y raw
  have z : PointAffine.ARM64.inputValue s 2 = p.z.raw.val := congrArg PointAdd.Point.z raw
  have decode (n : Nat) (bound : n < PointAffine.prime) (v : Montgomery) (eq : n = v.raw.val) :
      Montgomery.toFin (PointAffine.ofResidue n bound) = Montgomery.toFin v := by
    apply Fin.ext
    rw [PointAffine.decode_residue, PointAffine.decode_residue]
    change Crypto.P256.ModPow.decodeMont PointAffine.prime (EthLib.Cryptography.Word64.rawOfNat n).val =
      Crypto.P256.ModPow.decodeMont PointAffine.prime v.raw.val
    rw [rawOfNat_val n (bound.trans (by decide +kernel)), eq]
  have x' := decode _ (c.canonical 0) p.x x
  have y' := decode _ (c.canonical 1) p.y y
  have z' := decode _ (c.canonical 2) p.z z
  change ((Montgomery.toFin (PointAffine.ofResidue _ (c.canonical 0)) *
      EthLib.Cryptography.Secp256r1.Fp.inv (Montgomery.toFin (PointAffine.ofResidue _ (c.canonical 2)))).val,
    (Montgomery.toFin (PointAffine.ofResidue _ (c.canonical 1)) *
      EthLib.Cryptography.Secp256r1.Fp.inv (Montgomery.toFin (PointAffine.ofResidue _ (c.canonical 2)))).val) = _
  rw [x', y', z']
  rfl

theorem spills_disjoint {base : BitVec 64} {s : State} (c : Entry base s) (off n : Nat) (fits : off + n ≤ 1216) :
    (regionSlice (frame s) off n).Disjoint (spills s) :=
  regionSlices_disjoint _ _ _ _ _ c.frameRead.valid fits (by change 1312 ≤ 1312; decide)

theorem setup_spills {base : BitVec 64} {s : State} (c : Entry base s)
    (yes : valid (inputValue s) = true) (q : BitVec 64) (within : (spills s).Contains q) :
    (mulPrepared s).mem.cells q = (framed s).mem.cells q := by
  have mem := prepared_memory c yes
  have preserved (m : Memory) (w : Crypto.P256.ModAdd.Words) (off : Nat) (fits : off + 32 ≤ 288) :
      (Crypto.P256.ModAdd.ARM64.writeLimbs m (local32 s off).base w).cells q = m.cells q :=
    write_outside _ _ rfl (local32_valid c off (by omega)) _ q
      (fun near => spills_disjoint c (928 + off) 32 (by omega) q ⟨near, within⟩)
  rw [mem.unit, preserved _ _ 96 (by decide), mem.second, preserved _ _ 64 (by decide),
    mem.first, preserved _ _ 32 (by decide), mem.scalar, preserved _ _ 0 (by decide)]

structure AffineReady (base : BitVec 64) (s t : State) (xy : Nat × Nat) : Prop where
  pc : t.pc = base + 236#64
  sp : t.sp = s.sp - 384#64
  pointer : t.readReg64 .x20 = s.readReg64 .x1
  live : t.status = .Running
  x : (readLimbs t.mem (t.sp + 224#64)).value = xy.1
  y : (readLimbs t.mem (t.sp + 256#64)).value = xy.2
  outside : ∀ q, ¬(frame s).Contains q → t.mem.cells q = s.mem.cells q
  spills : ∀ q, (Crypto.P256.PublicKey.ARM64.spills s).Contains q → t.mem.cells q = (framed s).mem.cells q

theorem affine_ready {base : BitVec 64} {s t out : State} {k : Nat} {p : PointMul.Point}
    (c : Entry base s) (yes : valid (inputValue s) = true)
    (mul : PointMul.ARM64.Result (mulEntered s) t k p)
    (inv : PointAffine.ARM64.Invocation (affineBase base) (affineEntered t))
    (result : PointAffine.ARM64.Result (affineEntered t) out inv.inputPoint) :
    AffineReady base s out (PointAffine.reference ⟨(PointMul.reference k p).x, (PointMul.reference k p).y, (PointMul.reference k p).z⟩) := by
  let xy := PointAffine.reference ⟨(PointMul.reference k p).x, (PointMul.reference k p).y, (PointMul.reference k p).z⟩
  have cMul := enter_mul c yes
  have e := Child.affine.prepared (mul_return_pc c yes mul)
  have value : PointAffine.ARM64.readPair out (affineEntered t) = xy :=
    result.output.trans (affine_reference inv (affine_input c yes mul))
  have sp : out.sp = t.sp := result.stack.trans e.stack
  have returned : out.pc = base + 236#64 := result.returns.trans e.link
  have addr : (PointAffine.ARM64.outputBuffer (affineEntered t)).base = out.sp + 224#64 :=
    e.output.trans (congrArg (· + 224#64) sp.symm)
  have x : (readLimbs out.mem (out.sp + 224#64)).value = xy.1 := by
    have hx : (readLimbs out.mem (PointAffine.ARM64.outputBuffer (affineEntered t)).base).value = xy.1 :=
      congrArg Prod.fst value
    rwa [addr] at hx
  have y : (readLimbs out.mem (out.sp + 256#64)).value = xy.2 := by
    have hy : (readLimbs out.mem ((PointAffine.ARM64.outputBuffer (affineEntered t)).base + 32#64)).value = xy.2 :=
      congrArg Prod.snd value
    rw [addr, BitVec.add_assoc] at hy
    exact hy
  have ptr : out.readReg64 .x20 = s.readReg64 .x1 :=
    (result.registers ⟨3, by decide⟩).trans ((Child.affine.keeps_output t).trans ((mul.saved ⟨3, by decide⟩).trans
      ((Child.multiply.keeps_output (mulPrepared s)).trans (prepare_mul c yes).output)))
  have unchanged : (affineEntered t).mem = t.mem := e.memory
  obtain ⟨fr, _, dst⟩ := affine_regions c yes mul
  have past (q : BitVec 64) (f : ¬(PointAffine.ARM64.stackBuffer (affineEntered t)).Contains q)
      (o : ¬(PointAffine.ARM64.outputBuffer (affineEntered t)).Contains q) : out.mem.cells q = t.mem.cells q :=
    (result.outside q f o).trans (congrArg (fun m => m.cells q) unchanged)
  refine ⟨returned, sp.trans (mul_return_stack c yes mul), ptr, result.live, x, y, ?_, ?_⟩
  · intro q away
    have frFits : 592 + 336 ≤ (frame s).bytes := by change 928 ≤ 1312; decide
    have dstFits : 1152 + 64 ≤ (frame s).bytes := by change 1216 ≤ 1312; decide
    exact (past q (fun hit => away (regionSlice_inside _ _ _ c.frameRead.valid frFits _ (fr ▸ hit)))
      (fun hit => away (regionSlice_inside _ _ _ c.frameRead.valid dstFits _ (dst ▸ hit)))).trans
      (mul_return_outside c yes mul q away)
  · intro q inSpills
    obtain ⟨mf, _, _, mo⟩ := child_regions c yes
    have g := past q (fun hit => spills_disjoint c 592 336 (by decide) q ⟨fr ▸ hit, inSpills⟩)
      (fun hit => spills_disjoint c 1152 64 (by decide) q ⟨dst ▸ hit, inSpills⟩)
    have m := mul.outside q (fun hit => spills_disjoint c 0 928 (by decide) q ⟨mf ▸ hit, inSpills⟩)
      (fun hit => spills_disjoint c 1056 96 (by decide) q ⟨mo ▸ hit, inSpills⟩)
    exact (g.trans m).trans ((congrArg (fun m => m.cells q) cMul.memory).trans (setup_spills c yes q inSpills))

theorem run_affine {base : BitVec 64} {s t : State} {events : List InstructionObservation} {k : Nat} {p : PointMul.Point}
    (c : Entry base s) (lit : TableValues base s) (place : Placement base s) (yes : valid (inputValue s) = true)
    (path : LinkedExecution (imagesAt base) s events t) (mul : PointMul.ARM64.Result (mulEntered s) t k p) :
    ∃ out trace, LinkedExecution (imagesAt base) t (Child.affine.events t ++ trace) out ∧
      AffineReady base s out (PointAffine.reference ⟨(PointMul.reference k p).x, (PointMul.reference k p).y, (PointMul.reference k p).z⟩) ∧
      trace.length ≤ 121067 := by
  have inv := affine_child_invocation c lit place yes path mul
  obtain ⟨mid, child, run, result, _⟩ := inv.execute
  exact ⟨_, _, (affine_call_replay c yes path mul).append (embed_affine run), affine_ready c yes mul inv result,
    PointAffine.ARM64.transcript_bound _ _ child⟩

end Crypto.P256.PublicKey.ARM64
