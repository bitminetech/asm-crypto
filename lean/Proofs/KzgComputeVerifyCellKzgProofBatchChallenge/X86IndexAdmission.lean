import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Validator
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

open Crypto.Baseline (Region Address)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.Poly1305.X86_64 (loaded)
open Crypto.KzgCellIndices.X86_64

variable {s v u : Cpu} {b : Buffers} {q : Request} {fixed : Region → Prop} {base : Address}

theorem Launch.indices (h : Launch s v u .indices base) (a : EntryData s b q fixed)
    (work : Working v b q q.m)
    (input : v.regs.get .rdi = b.cellIndices.data)
    (count : v.regs.get .rsi = v.regs.get .rsp + 8#64)
    (code : fixed ⟨CallSite.indices.target base,39⟩)
    (ret : canonical (CallSite.indices.link base) = true)
    (rom : loaded instructions (CallSite.indices.target base) u) :
    IndexEntry b q (stack s) fixed (CallSite.indices.target base) u := by
  obtain ⟨raw,_,prepared⟩ := (h.stable a work.ready).transport work.ready work.payload
  have addr := h.second.trans count
  have area : countRegion u = regionSlice (locals v) 8 8 := by
    rw [countRegion,addr]
    rfl
  refine ⟨work.ready,raw,h.pc,code,h.first.trans input,h.frame.align,h.live.trans work.live,
    ?_,?_,?_,?_,?_,h.frame.link,h.frame.held,rom⟩
  · rw [h.link]
    exact ret
  · rw [loadedCount,addr,byteView_read64,← work.n,byteView_read64 v.mem]
    exact h.localData.word work.frame.valid 8 (by change 8 + 8 ≤ 24;decide)
  · rw [addr,← h.sp,BitVec.add_assoc]
    have aligned := h.frame.align
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  · rw [area]
    exact regionSlice_valid _ _ _ work.frame.valid (by change _ ≤ 24;decide)
  · rw [area,h.localEq]
    have sub := regionSlice_inside (locals (saved s)) 8 8 a.local_frame.valid (by change _ ≤ 24;decide)
    exact fun p hit => a.local_inside p (sub p hit)

#print axioms Launch.indices
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
