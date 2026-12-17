import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Validator
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

open Crypto.Baseline (Address Region Authority)
open Crypto.Kzg.FrToBytes.X86_64
open Crypto.HMACSHA256 (regionSlice stackRegion_slice regionSlice_valid regionSlice_inside stackRegion_valid)

variable {s v u : Cpu} {b : Buffers} {q : Request} {fixed : Region → Prop} {base : Address}
variable {auth : Authority}

theorem Launch.encoder (h : Launch s v u .encode base) (a : EntryData s b q fixed)
    (ready : b.Ready q) (input : v.regs.get .rdi = b.field.base)
    (dest : v.regs.get .rsi = b.challenge)
    (rom : ComputeImage (CallSite.encode.target base) u auth)
    (rights : AccessRights b (stack s) fixed auth)
    (ret : canonical (CallSite.encode.link base) = true)
    (constants : fixed (constantsRegion (CallSite.encode.target base)))
    (images : ∀ r, fixed (imageRegion (CallSite.encode.target base) r)) (live : v.ms = none) :
    EncodeEntry b q (stack s) fixed (CallSite.encode.target base) auth u := by
  have wide : wideStack u = regionSlice (stack s) 2336 240 := by
    rw [stack,stackRegion_slice _ _ _ _ (by decide),wideStack,Crypto.Kzg.FrCanonical.X86_64.stack,
      h.frame.level,BitVec.sub_sub]
    rfl
  refine ⟨ready,h.pc,h.first.trans input,h.second.trans dest,h.frame.align,?_,?_,?_,
    rom,constants,images,h.live.trans live,h.frame.inside 232 (by decide),h.frame.held,
    rights.read,rights.write⟩
  · rw [h.link]
    exact ret
  · rw [wide]
    exact regionSlice_valid _ _ _ a.regions.stackValid (by change _ ≤ 2648;decide)
  · rw [wide]
    exact regionSlice_inside _ _ _ a.regions.stackValid (by change _ ≤ 2648;decide)

#print axioms Launch.encoder
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
