import Proofs.KzgExtendedCells.RISCVPass
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.ExtendedCells.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.Fft (Request Layout)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64 (Reg reg_put Access memoryEvent)
open Crypto.Kzg.FrInverse.RISCV64 (framed entered_frame_matches)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_outside_delta canRead_cells_eq canWrite_cells_eq
  canWrite_write64)
open Crypto.HMACSHA256 (regionSlice_valid)
open Crypto.RISCV64.SailPort

open Crypto.Kzg.Fft (Represents cells Reversed)
open Crypto.Kzg.RootsOfUnity (Prefix)
open Crypto.KzgBitReversal (address_in_arena reversed address)
open Crypto.ARM64.Imported (read8_of_cell)


structure Turn (base : Addr) (s u : CPU) : Prop where
  stable : Stable base s u
  copies : Copies s u
  pc : u.pc = reversalBase base
  dest : u.reg 10#5 = s.reg 11#5
  order : u.reg 11#5 = inputAddress base riscvReversalOrderDelta
  stride : u.reg 12#5 = inputAddress base riscvReversalStrideDelta
  link : u.reg 1#5 = base + 122#64
  roots : Prefix u.mem (table s).base 8192 8192
  permutation : ∀ t, Reversed (poly s) u.mem t 13 → Represents (cells (poly s) t) (extended (source s))

variable {base : Addr} {s u : CPU}

private theorem changed_pc_reg (t : CPU) (pc : Addr) (r : Reg) :
    ({t with pc := pc} : CPU).reg r = t.reg r := rfl
private theorem changed_pc_mem (t : CPU) (pc : Addr) : ({t with pc := pc} : CPU).mem = t.mem := rfl
private theorem put_mem (t : CPU) (r : Reg) (v : Addr) : (t.put r v).mem = t.mem := rfl
private theorem advance_mem (t : CPU) (n : Nat) : (t.advance n).mem = t.mem := rfl

variable {out : CPU}
open Crypto.RISCV64 (BorrowAgreement reg_advance)
theorem reversal_register (base : Addr) (u : CPU) (r : Reg) :
    (reversalEntry base u).reg r = ((reversalReady base u).put 1#5 (base + 122#64)).reg r := by
  unfold reversalEntry
  exact changed_pc_reg ((reversalReady base u).put 1#5 (base + 122#64)) (reversalBase base) r

theorem reversal_carry (c : Invocation base s) (h : Stable base s u)
    (agree : BorrowAgreement (scope base s).protected (reversalEntry base u) out)
    (grants : Grants base s u out) : Stable base s out ∧ Preserved s u.mem out.mem := by
  refine Stable.through (v := reversalEntry base u) h c agree grants ?_ ?_ ?_ ?_
  · simp (config := {decide := true}) only [reversal_register,reversalReady,reg_put,reg_advance,if_false,if_true]
  · simp (config := {decide := true}) only [reversal_register,reversalReady,reg_put,reg_advance,if_false,if_true]
  · simp (config := {decide := true}) only [reversal_register,reversalReady,reg_put,reg_advance,if_false,if_true]
  · unfold reversalEntry
    refine (changed_pc_mem ((reversalReady base u).put 1#5 (base + 122#64)) (reversalBase base)).trans ?_
    simp only [reversalReady,put_mem,advance_mem]

theorem AfterFft.turn (c : Invocation base s) (env : Environment base s) (tick : Nat)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m u) (p : AfterFft base s u) :
    ∃ n out, Step env tick m u (reversalTrace base) n out ∧ Turn base s out := by
  have h := p.stable
  obtain ⟨serial,access⟩ := reversal_path c p.pc h.fixed
  obtain ⟨n,t,step,agree,grants⟩ := move c env tick board view h.fixed serial access
  have carry := reversal_carry c h agree grants
  obtain ⟨stable,same⟩ := carry
  have loc : t.pc = reversalBase base := agree.pc.symm
  have powers := prefix_cells c.tableValid p.roots same.tableEq
  have data (after : Arm64.Memory) (bit : Reversed (poly s) t.mem after 13) :
      Represents (cells (poly s) after) (extended (source s)) := by
    apply p.permutation
    funext i j
    exact (congrFun (congrFun bit i) j).trans (read8_of_cell _ (same.polyEq _
      (address_in_arena (base := (poly s).base) (bits := 13) (stride := 32) c.polyValid (reversed 13 i) j)))
  refine ⟨n,t,step,stable,⟨?_,?_,?_⟩,loc,?_,?_,?_,?_,powers,data⟩
  all_goals rw [project agree]
  all_goals simp (config := {decide := true}) [reversal_register,reversalReady,reg_put,p.copies.vals,p.copies.roots,p.copies.dst]

end Crypto.Kzg.ExtendedCells.RISCV64
