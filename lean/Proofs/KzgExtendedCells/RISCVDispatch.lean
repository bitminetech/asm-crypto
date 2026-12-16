import Proofs.KzgExtendedCells.RISCVPrepared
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

open Crypto.Kzg.Fft (Represents cells)

structure Ready (base : Addr) (s u : CPU) : Prop where
  stable : Stable base s u
  copies : Copies s u
  h : Handoff base s u
  data : Represents (cells (poly s) u.mem) (padded (source s))

variable {base : Addr} {s u : CPU}

private theorem changed_pc_reg (t : CPU) (pc : Addr) (r : Reg) :
    ({t with pc := pc} : CPU).reg r = t.reg r := rfl
private theorem changed_pc_mem (t : CPU) (pc : Addr) : ({t with pc := pc} : CPU).mem = t.mem := rfl
private theorem put_mem (t : CPU) (r : Reg) (v : Addr) : (t.put r v).mem = t.mem := rfl
private theorem advance_mem (t : CPU) (n : Nat) : (t.advance n).mem = t.mem := rfl

variable {out : CPU}
open Crypto.RISCV64 (BorrowAgreement reg_advance)
theorem fft_register (base : Addr) (u : CPU) (r : Reg) :
    (fftEntry base u).reg r = ((fftReady base u).put 1#5 (base + 100#64)).reg r := by
  unfold fftEntry
  exact changed_pc_reg ((fftReady base u).put 1#5 (base + 100#64)) (fftBase base) r

theorem fft_carry (c : Invocation base s) (h : Stable base s u)
    (agree : BorrowAgreement (scope base s).protected (fftEntry base u) out)
    (grants : Grants base s u out) : Stable base s out ∧ Preserved s u.mem out.mem := by
  refine Stable.through (v := fftEntry base u) h c agree grants ?_ ?_ ?_ ?_
  · simp (config := {decide := true}) only [fft_register,fftReady,reg_put,reg_advance,if_false,if_true]
  · simp (config := {decide := true}) only [fft_register,fftReady,reg_put,reg_advance,if_false,if_true]
  · simp (config := {decide := true}) only [fft_register,fftReady,reg_put,reg_advance,if_false,if_true]
  · unfold fftEntry
    refine (changed_pc_mem ((fftReady base u).put 1#5 (base + 100#64)) (fftBase base)).trans ?_
    simp only [fftReady,put_mem,advance_mem]

theorem Prepared.dispatch (c : Invocation base s) (env : Environment base s) (tick : Nat)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m u) (p : Prepared base s u) :
    ∃ n out, Step env tick m u (fftTrace base) n out ∧ Ready base s out := by
  have h := p.stable
  obtain ⟨serial,access⟩ := fft_path c p.pc h.fixed
  obtain ⟨n,t,step,agree,grants⟩ := move c env tick board view h.fixed serial access
  have carry := fft_carry c h agree grants
  obtain ⟨stable,same⟩ := carry
  have loc : t.pc = fftBase base := agree.pc.symm
  have data := same_array c.polyValid rfl p.data same.polyEq
  have powers := prefix_cells c.tableValid p.roots same.tableEq
  refine ⟨n,t,step,stable,⟨?_,?_,?_⟩,⟨loc,stable.stack,?_,?_,?_,?_,?_,stable.fixed,stable.read,
    stable.write,canonical_array data,powers⟩,data⟩
  all_goals rw [project agree]
  all_goals simp (config := {decide := true}) [fft_register,fftReady,reg_put,p.copies.vals,p.copies.roots,p.copies.dst,inverseFlag]

end Crypto.Kzg.ExtendedCells.RISCV64
