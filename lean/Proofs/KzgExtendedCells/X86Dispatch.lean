import Proofs.KzgExtendedCells.X86Prepared
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.ExtendedCells.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.Fft (Request Layout)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrPow.X86_64 (same_cell_of_read abiPlatform)
open Crypto.Kzg.FrInverse.X86_64 (framed framed_stack framed_pc)
open Crypto.X86_64 (byteView_write64)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_outside_delta canRead_cells_eq canWrite_cells_eq
  canWrite_write64)
open Crypto.HMACSHA256 (regionSlice_valid)

open Crypto.Kzg.Fft (Represents cells)

structure Ready (profile : Profile) (base : Val) (s u : Cpu) : Prop where
  stable : Stable profile base s u
  copies : Copies s u
  h : Handoff profile base s u
  data : Represents (cells (poly s) (byteView u.mem)) (padded (source s))

variable {profile : Profile} {base : Val} {s u : Cpu}

theorem Prepared.dispatch (c : Invocation profile base s) (env : Environment c) (tick : Nat)
    (im : FftImage c) (p : Prepared profile base s u) :
    ∃ out, Step (c := c) env tick u (fftTrace profile base (s.regs.get .rsp - 56#64)) out ∧
      Ready profile base s out := by
  have h := p.stable
  have path := fft_path c p.pc h.live p.stack im.target h.fixed
  rw [p.stack] at path
  obtain ⟨m,step,mem⟩ := move c env tick path
  let t := {fftEntry profile base u with mem := m}
  have sameMem : (fftEntry profile base u).mem = u.mem.writeSize .q (childStack s) (base + 95#64) := by
    simp only [fftEntry,p.stack,childStack,BitVec.sub_sub]
    rfl
  have live : t.ms = none := by simp only [t,fftEntry,fftReady,h.live]
  obtain ⟨stable,same,l⟩ := h.through c step live (v := fftEntry profile base u) mem _ sameMem
  have sp : t.regs.get .rsp = childStack s := by
    simp [t,fftEntry,p.stack,childStack,BitVec.sub_sub]
  have ret : t.mem.readSize .q (t.regs.get .rsp) = base + 95#64 := by rw [sp];exact l
  have data := same_array c.polyValid rfl p.data same.polyEq
  have powers := prefix_cells c.tableValid p.roots same.tableEq
  refine ⟨t,step,stable,⟨?_,?_,?_⟩,⟨⟨rfl,live,sp,?_,?_,?_,?_,ret⟩,stable.fixed,canonical_array data,powers⟩,data⟩
  all_goals simp (config := {decide := true}) [t,fftEntry,fftReady,Regs.get_set_ne,p.copies.vals,p.copies.roots,p.copies.dst,
    inverseFlag,orderRegion]

end Crypto.Kzg.ExtendedCells.X86_64
