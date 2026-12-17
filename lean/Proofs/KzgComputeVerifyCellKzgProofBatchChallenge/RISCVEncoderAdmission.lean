import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVValidator
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

open Crypto.Baseline (Address Region Authority)
open Crypto.Kzg.FrToBytes.RISCV64
open Crypto.HMACSHA256 (regionSlice stackRegion_slice regionSlice_valid regionSlice_inside stackRegion_valid)

variable {s v u : CPU} {b : Buffers} {q : Request} {fixed : Region → Prop} {base : Address}

theorem Launch.encoder (h : Launch s v u .encode base)
    (ready : b.Ready q) (input : v.reg 10#5 = b.field.base)
    (dest : v.reg 11#5 = b.challenge)
    (rom : ComputeImage (CallSite.encode.target base) u)
    (rights : AccessRights b (stack s) fixed u)
    (ret : (CallSite.encode.link base).toNat % 2 = 0)
    (constants : fixed (constantsRegion (CallSite.encode.target base)))
    (images : ∀ r, fixed (imageRegion (CallSite.encode.target base) r)) :
    EncodeEntry b q (stack s) fixed (CallSite.encode.target base) u := by
  have size : 368 ≤ (u.reg 2#5).toNat := Nat.le_trans (by decide) h.frame.room
  refine ⟨ready,h.pc,h.first.trans input,h.second.trans dest,h.frame.align,?_,
    stackRegion_valid _ 368 size,h.frame.inside 368 (by decide),
    rom,constants,images,size,rights.read,rights.write⟩
  rw [h.link]
  exact ret

#print axioms Launch.encoder
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
