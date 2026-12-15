import Proofs.P256ECDH.RISCVAffineResources
import Proofs.P256PointAffine.RISCVTraceBound

namespace Crypto.P256.ECDH.RISCV64

open Crypto.P256.PublicKey (orderWords valid)

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)
open Crypto.P256.PointAdd.RISCV64 (pointAt residues)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open EthLib.Cryptography.Secp256r1 (Montgomery)
open EthLib.Cryptography.Word64 (rawOfNat_val)

set_option maxRecDepth 19500
set_option maxHeartbeats 1100000

private theorem affine_input_reference {base : Addr} {s : CPU} {p : PointMul.Point}
    (c : PointAffine.RISCV64.Invocation base s)
    (raw : pointAt s (PointAffine.RISCV64.inputBuffer s).base = residues p) :
    PointAffine.reference c.inputPoint = PointAffine.reference ⟨p.x, p.y, p.z⟩ := by
  let a := (PointAffine.RISCV64.inputBuffer s).base
  have x : PointAffine.RISCV64.inputValue s 0 = p.x.raw.val := by
    have eq : (readLimbs s.mem a).value = p.x.raw.val := congrArg PointAdd.Point.x raw
    unfold PointAffine.RISCV64.inputValue
    change (readLimbs s.mem (a + 0#64)).value = _
    rwa [BitVec.add_zero]
  have y : PointAffine.RISCV64.inputValue s 1 = p.y.raw.val := congrArg PointAdd.Point.y raw
  have z : PointAffine.RISCV64.inputValue s 2 = p.z.raw.val := congrArg PointAdd.Point.z raw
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

structure AffineReady (base : Addr) (s t : CPU) (xy : Nat × Nat) : Prop where
  pc : t.pc = base + 468#64
  sp : t.reg 2#5 = s.reg 2#5 - 400#64
  pointer : t.reg 18#5 = s.reg 12#5
  x : (readLimbs t.mem (t.reg 2#5 + 224#64)).value = xy.1
  y : (readLimbs t.mem (t.reg 2#5 + 256#64)).value = xy.2
  outside : ∀ q, ¬(frame s).Contains q → t.mem.cells q = s.mem.cells q
  spills : ∀ q, (PointMul.RISCV64.saved s).Contains q → t.mem.cells q = (saved s).mem.cells q

theorem affine_ready {base : Addr} {s t out : CPU} {p : PointMul.Point}
    [Prefix s] (c : Invocation base s) (yes : valid (inputValue s) = true)
    (mul : PointMul.RISCV64.Result (mulEntered s) t p)
    (inv : PointAffine.RISCV64.Invocation (affineBase base) (affineEntered t))
    (result : PointAffine.RISCV64.Result (affineEntered t) out inv.inputPoint) :
    AffineReady base s out (PointAffine.reference ⟨p.x, p.y, p.z⟩) := by
  have e := enter_affine (mul_return_pc c yes mul)
  have output := result.output.trans (affine_input_reference inv (affine_input_point c yes mul))
  have sp : out.reg 2#5 = t.reg 2#5 := result.stack.trans e.stack
  have returned : out.pc = base + 468#64 := result.returns.trans e.link
  have outAddr : (PointAffine.RISCV64.outputBuffer (affineEntered t)).base = out.reg 2#5 + 224#64 :=
    e.output.trans (congrArg (· + 224#64) sp.symm)
  have atX : (readLimbs out.mem (out.reg 2#5 + 224#64)).value =
      (PointAffine.reference ⟨p.x, p.y, p.z⟩).1 := by
    have pair : (readLimbs out.mem (PointAffine.RISCV64.outputBuffer (affineEntered t)).base).value = _ :=
      congrArg Prod.fst output
    rwa [outAddr] at pair
  have atY : (readLimbs out.mem (out.reg 2#5 + 256#64)).value =
      (PointAffine.reference ⟨p.x, p.y, p.z⟩).2 := by
    have pair : (readLimbs out.mem ((PointAffine.RISCV64.outputBuffer (affineEntered t)).base + 32#64)).value = _ :=
      congrArg Prod.snd output
    rw [outAddr, BitVec.add_assoc] at pair
    exact pair
  have storePtr : (mulPrepared s).reg 18#5 = (tested s).reg 18#5 := by
    rw [← prepared_from_setup]
    exact keeps_register setupMul (tested s) 18#5 (by decide +kernel)
  have childPtr : (mulEntered s).reg 18#5 = (mulPrepared s).reg 18#5 :=
    keeps_register (mulArguments ++ [callMul]) (mulPrepared s) 18#5 (by decide +kernel)
  have affinePtr : (affineEntered t).reg 18#5 = t.reg 18#5 :=
    keeps_register (affineArguments ++ [callAffine]) t 18#5 (by decide +kernel)
  have ptr : out.reg 18#5 = s.reg 12#5 :=
    (result.registers ⟨3, by decide⟩).trans (affinePtr.trans ((mul.savedRegs ⟨3, by decide⟩).trans
      (childPtr.trans (storePtr.trans ((native_gate c).output.trans (enter_native c).output)))))

  obtain ⟨fr, _, dst⟩ := affine_regions c yes mul
  have unchanged : (affineEntered t).mem = t.mem := e.memory
  have outMemory (q : Addr) (a : ¬(PointAffine.RISCV64.stackBuffer (affineEntered t)).Contains q)
      (b : ¬(PointAffine.RISCV64.outputBuffer (affineEntered t)).Contains q) : out.mem.cells q = t.mem.cells q :=
    (result.outside q a b).trans (congrArg (fun m => m.cells q) unchanged)
  refine ⟨returned, sp.trans (mul_return_stack c yes mul), ptr, atX, atY, ?_, ?_⟩
  · intro q outside
    have frFit : 608 + 384 ≤ (frame s).bytes := by change 992 ≤ 1392; decide
    have dstFit : 1216 + 64 ≤ (frame s).bytes := by change 1280 ≤ 1392; decide
    have same := outMemory q
      (fun hit => outside (regionSlice_inside _ _ _ c.memoryRead.valid frFit _ (fr ▸ hit)))
      (fun hit => outside (regionSlice_inside _ _ _ c.memoryRead.valid dstFit _ (dst ▸ hit)))
    exact same.trans (mul_return_outside c yes mul q outside)
  · intro q spill
    obtain ⟨mulFr, _, _, mulDst⟩ := mulCallRegions c yes
    have f := outMemory q
      (fun hit => spills_disjoint c 608 384 (by decide) q ⟨fr ▸ hit, spill⟩)
      (fun hit => spills_disjoint c 1216 64 (by decide) q ⟨dst ▸ hit, spill⟩)
    have m := mul.outside q
      (fun hit => spills_disjoint c 0 992 (by decide) q ⟨mulFr ▸ hit, spill⟩)
      (fun hit => spills_disjoint c 1120 96 (by decide) q ⟨mulDst ▸ hit, spill⟩)
    exact (f.trans m).trans ((congrArg (fun m => m.cells q) (mul_entered c yes).memory).trans (setup_spills c yes q spill))

theorem run_affine {base : Addr} {s t : CPU} {p : PointMul.Point} {events : List (List Access)}
    [Prefix s] (c : Invocation base s) (yes : valid (inputValue s) = true) (front : Replay (imagesAt base) s events t)
    (mul : PointMul.RISCV64.Result (mulEntered s) t p)
    (fetchPadding : ∀ r : PointAffine.RISCV64.PowerImage,
      s.mem.canExec (codeRegion base (.affine (.leaf r))).base (codeRegion base (.affine (.leaf r))).bytes = true) :
    ∃ out trace,
      Replay (imagesAt base) t (observations (affineArguments ++ [callAffine]) t ++ trace) out ∧
      AffineReady base s out (PointAffine.reference ⟨p.x, p.y, p.z⟩) ∧
      trace.length ≤ PointAffine.RISCV64.stepBound := by
  have edge := affine_call_replay c front (mul_return_pc c yes mul)
  have e := enter_affine (mul_return_pc c yes mul)
  have inv := affine_child_invocation c yes front mul fetchPadding
  obtain ⟨powered, child, run, result, _⟩ := inv.execute
  let out := PointAffine.RISCV64.closeFrame (PointAffine.RISCV64.afterProducts powered)
  exact ⟨out, _, edge.append (embed_affine run), affine_ready c yes mul inv result,
    PointAffine.RISCV64.transcript_bound _ _ child⟩

end Crypto.P256.ECDH.RISCV64
