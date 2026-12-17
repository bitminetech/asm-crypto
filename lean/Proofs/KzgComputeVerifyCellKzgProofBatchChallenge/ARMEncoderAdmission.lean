import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMValidator
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

open Crypto.Baseline (Address Region Authority)
open Crypto.Kzg.FrToBytes.ARM64
open Crypto.HMACSHA256 (regionSlice stackRegion_slice regionSlice_valid regionSlice_inside stackRegion_valid)

variable {s v u : State} {b : Buffers} {q : Request} {fixed : Region → Prop} {base : Address}

theorem Launch.encoder (h : Launch s v u .encode base)
    (ready : b.Ready q) (input : v.readReg64 .x0 = b.field.base)
    (dest : v.readReg64 .x1 = b.challenge)
    (rom : ComputeImage (CallSite.encode.target base) u)
    (rights : AccessRights b (stack s) fixed u)
    (ret : (CallSite.encode.link base).toNat % 4 = 0)
    (constants : fixed (constantsRegion (CallSite.encode.target base)))
    (code : fixed (codeRegion (CallSite.encode.target base)))
    (canon : fixed (canonicalRegion (CallSite.encode.target base)))
    (mul : fixed (multiplyRegion (CallSite.encode.target base)))
    (live : v.status = .Running) :
    EncodeEntry b q (stack s) fixed (CallSite.encode.target base) u := by
  have size : 256 ≤ (u.sp).toNat := Nat.le_trans (by decide) h.frame.room
  refine ⟨ready,h.pc,h.first.trans input,h.second.trans dest,h.frame.align,?_,
    stackRegion_valid _ 256 size,h.frame.inside 256 (by decide),
    rom,constants,code,canon,mul,h.status.trans live,rights.read,rights.write⟩
  rw [h.link]
  exact ret

#print axioms Launch.encoder
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
