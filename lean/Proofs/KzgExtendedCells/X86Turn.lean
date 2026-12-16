import Proofs.KzgExtendedCells.X86Pass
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

open Crypto.Kzg.Fft (Represents cells Reversed)
open Crypto.Kzg.RootsOfUnity (Prefix)
open Crypto.KzgBitReversal (address_in_arena reversed address)
open Crypto.ARM64.Imported (read8_of_cell)


structure Turn (profile : Profile) (base : Val) (s u : Cpu) : Prop where
  stable : Stable profile base s u
  copies : Copies s u
  pc : u.rip = reversalBase profile base
  dest : u.regs.get .rdi = s.regs.get .rsi
  order : u.regs.get .rsi = (orderRegion profile base).base
  stride : u.regs.get .rdx = (strideRegion profile base).base
  stack : u.regs.get .rsp = childStack s
  link : u.mem.readSize .q (u.regs.get .rsp) = base + 117#64
  roots : Prefix (byteView u.mem) (table s).base 8192 8192
  permutation : ∀ t, Reversed (poly s) (byteView u.mem) t 13 → Represents (cells (poly s) t) (extended (source s))

variable {profile : Profile} {base : Val} {s u : Cpu}

theorem AfterFft.turn (c : Invocation profile base s) (env : Environment c) (tick : Nat)
    (p : AfterFft profile base s u) :
    ∃ out, Step (c := c) env tick u (reversalTrace profile base (s.regs.get .rsp - 56#64)) out ∧
      Turn profile base s out := by
  have h := p.stable
  have path := reversal_path c p.pc h.live p.stack (by simpa using (c.reversalExecute.code 0 (by decide +kernel)).1) h.fixed
  rw [p.stack] at path
  obtain ⟨m,step,mem⟩ := move c env tick path
  let t := {reversalEntry profile base u with mem := m}
  have sameMem : (reversalEntry profile base u).mem = u.mem.writeSize .q (childStack s) (base + 117#64) := by
    simp only [reversalEntry,p.stack,childStack,BitVec.sub_sub]
    rfl
  have live : t.ms = none := by simp only [t,reversalEntry,reversalReady,h.live]
  obtain ⟨stable,same,l⟩ := h.through c step live (v := reversalEntry profile base u) mem _ sameMem
  have sp : t.regs.get .rsp = childStack s := by
    simp [t,reversalEntry,p.stack,childStack,BitVec.sub_sub]
  have ret : t.mem.readSize .q (t.regs.get .rsp) = base + 117#64 := by rw [sp];exact l
  have powers := prefix_cells c.tableValid p.roots same.tableEq
  have data (after : Arm64.Memory) (bit : Reversed (poly s) (byteView t.mem) after 13) :
      Represents (cells (poly s) after) (extended (source s)) := by
    apply p.permutation
    funext i j
    exact (congrFun (congrFun bit i) j).trans (read8_of_cell _ (same.polyEq _
      (address_in_arena (base := (poly s).base) (bits := 13) (stride := 32) c.polyValid (reversed 13 i) j)))
  refine ⟨t,step,stable,⟨?_,?_,?_⟩,rfl,?_,?_,?_,sp,ret,powers,data⟩
  all_goals simp (config := {decide := true}) [t,reversalEntry,reversalReady,Regs.get_set_ne,p.copies.vals,p.copies.roots,p.copies.dst,
    strideRegion,orderRegion]

end Crypto.Kzg.ExtendedCells.X86_64
