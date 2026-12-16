import Proofs.KzgExtendedCells.X86Advance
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

open Crypto.ChaCha20.X86_64 (execute)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Kzg.FrPow.X86_64 (region_data)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted)

def subOp : Instr := ⟨.bin .sub .q (.reg .rax) (.imm 8), 4⟩
def readOp : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi, index := some .rax}), 4⟩
def lowOp : Instr := ⟨.mov .q (.mem {base := some .rsi, index := some .rax}) (.reg .rdx), 4⟩
def highOp : Instr := ⟨.mov .q (.mem {base := some .rsi, index := some .rax, disp := 131072}) (.reg .rcx), 8⟩

def padTrace (base : Val) (src dst : Region) (i : Nat) : List Event :=
  let k := current true i
  [(base + 30,subOp,[]),(base + 34,readOp,[⟨false,limb src k,8⟩]),
   (base + 38,lowOp,[⟨true,limb dst k,8⟩]),(base + 42,highOp,[⟨true,limb dst (16384 + k),8⟩]),
   (base + 50,padBranch,[])]

variable {profile : Profile} {base : Val} {s u : Cpu} {i : Nat} (c : Invocation profile base s) (p : Pad profile base s u i)

include p in
theorem Pad.trace (hi : i < 16384) :
    observations (padCode ++ [padBranch]) u = padTrace base (coeff s) (poly s) i := by
  simp only [observations,padCode,padBranch,List.cons_append,List.nil_append,Crypto.HMACSHA256.X86_64.rangeEvents]
  rw [step_sub_reg_imm _ _ _ p.live,step_mov_reg_mem _ _ _ (by exact p.live) rfl,
    step_mov_mem_reg _ _ .rdx (by exact p.live) rfl,step_mov_mem_reg _ _ .rcx (by exact p.live) rfl]
  simp (config := {decide := true}) [padTrace,subOp,readOp,lowOp,highOp,padBranch,
    Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
    Regs.get_set_ne,BitVec.add_assoc,Cpu.getReg,Flags.subResult,Size.bytes,
    Value.trunc_q,Value.writeView_q,Ea.addr,Ea.offset,Scale.toVal,p.low,p.src,p.left,
    p.position hi,limb,Nat.mul_add,BitVec.ofNat_add]
  have h : BitVec.ofNat 64 (8 * (16384 - i)) - 8#64 = BitVec.ofNat 64 (8 * current true i) := index_word i hi
  rw [h,BitVec.add_comm _ 131072#64]
  exact ⟨rfl,rfl⟩

include c p in
theorem Pad.path (hi : i < 16384) :
    LinkedReplay (family profile base) c.authority u (padTrace base (coeff s) (poly s) i) (padOut u) := by
  have target : canonical u.rip = true := by
    rw [p.position hi];exact (c.parentExecute.code 30 (by cases profile <;> decide +kernel)).1
  have steps := pad_effect u p.live target
  rw [←p.trace hi]
  change LinkedReplay _ _ _ _ (paddedStep u)
  rw [←steps]
  refine fragment_replay (pad_checked profile) (p.position hi) (c.reload (u := u) p.fixed) c.wrapper_code ?_
    ((congrArg Cpu.ms steps).trans p.live)
  intro e seen a member
  rw [p.trace hi,padTrace] at seen
  simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
  have lt := current_lt true hi
  rcases seen with rfl | rfl | rfl | rfl | rfl <;> try solve | cases member
  · obtain rfl := List.mem_singleton.mp member
    exact region_data c.authority _ c.coeff_valid false (fun r h => c.readable r (.inl (c.coeff_in r h)))
      _ _ (by change 8 * current true i + 8 ≤ 131072;omega)
  · obtain rfl := List.mem_singleton.mp member
    exact region_data c.authority _ c.polyValid true (fun r h => c.writable r (.inr (.inr (.inl h))))
      _ _ (by change 8 * current true i + 8 ≤ 262144;omega)
  · obtain rfl := List.mem_singleton.mp member
    exact region_data c.authority _ c.polyValid true (fun r h => c.writable r (.inr (.inr (.inl h))))
      _ _ (by change 8 * (16384 + current true i) + 8 ≤ 262144;omega)

end Crypto.Kzg.ExtendedCells.X86_64
