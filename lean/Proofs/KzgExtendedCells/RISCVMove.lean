import Proofs.KzgExtendedCells.RISCVCursor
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
open Crypto.Kzg.Fft (Represents cells)
open Crypto.Kzg.RootsOfUnity (Prefix)
open Crypto.Kzg.BatchInverse (slot)
open Crypto.RISCV64.SailPort

variable {base : Addr} {s u out : CPU} {i tick : Nat} (c : Invocation base s) (env : Environment base s)

private theorem changed_pc_reg (t : CPU) (pc : Addr) (r : Reg) :
    ({t with pc := pc} : CPU).reg r = t.reg r := rfl
private theorem changed_pc_mem (t : CPU) (pc : Addr) : ({t with pc := pc} : CPU).mem = t.mem := rfl
private theorem put_mem (t : CPU) (r : Reg) (v : Addr) : (t.put r v).mem = t.mem := rfl
private theorem advance_mem (t : CPU) (n : Nat) : (t.advance n).mem = t.mem := rfl


open Crypto.RISCV64 (BorrowAgreement reg_advance)
theorem encode_register (base : Addr) (u : CPU) (r : Reg) :
    (encodeEntry base u).reg r = ((encodeReady u).put 1#5 (base + 132#64)).reg r := by
  unfold encodeEntry
  exact changed_pc_reg ((encodeReady u).put 1#5 (base + 132#64)) (encodeBase base) r

theorem encode_carry (c : Invocation base s) (h : Stable base s u)
    (agree : BorrowAgreement (scope base s).protected (encodeEntry base u) out)
    (grants : Grants base s u out) : Stable base s out ∧ Preserved s u.mem out.mem := by
  refine Stable.through (v := encodeEntry base u) h c agree grants ?_ ?_ ?_ ?_
  · simp (config := {decide := true}) only [encode_register,encodeReady,reg_put,reg_advance,if_false,if_true]
  · simp (config := {decide := true}) only [encode_register,encodeReady,reg_put,reg_advance,if_false,if_true]
  · simp (config := {decide := true}) only [encode_register,encodeReady,reg_put,reg_advance,if_false,if_true]
  · unfold encodeEntry
    refine (changed_pc_mem ((encodeReady u).put 1#5 (base + 132#64)) (encodeBase base)).trans ?_
    simp only [encodeReady,put_mem,advance_mem]

include c env in
theorem Transformed.beginLoop
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m u)
    (p : Transformed base s u) :
    ∃ n out, Step env tick m u (initTrace base) n out ∧ Loop base s out 0 := by
  have h := p.stable
  obtain ⟨serial,access⟩ := init_path c p.pc h.fixed
  obtain ⟨n,t,step,agree,grants⟩ := move c env tick board view h.fixed serial access
  obtain ⟨stable,same⟩ := h.through c agree grants (by simp (config := {decide := true}) only [initOut,nextOut,advanced,reg_advance,changed_pc_reg,reg_put,if_true,if_false]) (by simp (config := {decide := true}) only [initOut,nextOut,advanced,reg_advance,changed_pc_reg,reg_put,if_true,if_false]) (by simp (config := {decide := true}) only [initOut,nextOut,advanced,reg_advance,changed_pc_reg,reg_put,if_true,if_false]) rfl
  have loc : t.pc = (initOut u).pc := agree.pc.symm
  have start : Written (output s) u.mem (extended (source s)) 0 := fun j hj => by omega
  have payload : Payload base s u 0 := ⟨h,p.roots,p.data,start⟩
  refine ⟨n,t,step,payload.keep c stable same,⟨?_,?_,?_⟩,?_,by omega⟩
  all_goals try rw [project agree]
  · simp (config := {decide := true}) [initOut,reg_advance,reg_put,p.copies.vals,slot,regionSlice,poly];rfl
  · simp (config := {decide := true}) [initOut,reg_advance,reg_put,p.copies.dst,slot,regionSlice,output];rfl
  · simp (config := {decide := true}) [initOut,reg_advance,reg_put]
  · apply loc.trans
    change u.pc + 2#64 = base + 124#64
    rw [p.pc,BitVec.add_assoc];rfl

include c env in
theorem Loop.issue
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m u)
    (p : Loop base s u i) (hi : i < 8192) :
    ∃ n out, Step env tick m u (encodeTrace base) n out ∧ Issued base s out i := by
  have h := p.payload.stable
  have pos : u.pc = base + 124#64 := by rw [p.pc,position,if_pos hi]
  obtain ⟨serial,access⟩ := encode_path c pos h.fixed
  obtain ⟨n,t,step,agree,grants⟩ := move c env tick board view h.fixed serial access
  obtain ⟨stable,same⟩ := encode_carry c h agree grants
  have loc : t.pc = (encodeEntry base u).pc := agree.pc.symm
  refine ⟨n,t,step,p.payload.keep c stable same,⟨?_,?_,?_⟩,
    ⟨hi,loc,?_,stable.stack,?_,?_,stable.fixed,stable.read,stable.write⟩⟩
  all_goals rw [project agree]
  all_goals simp (config := {decide := true}) [encode_register,encodeReady,reg_advance,reg_put,p.cursor.src,p.cursor.dst,p.cursor.left]

include c env in
theorem Encoded.advance
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m u)
    (p : Encoded base s u i) (hi : i < 8192) :
    ∃ n out, Step env tick m u (nextTrace base) n out ∧ Loop base s out (i+1) := by
  have h := p.payload.stable
  obtain ⟨serial,access⟩ := next_path c p.pc h.fixed
  obtain ⟨n,t,step,agree,grants⟩ := move c env tick board view h.fixed serial access
  obtain ⟨stable,same⟩ := h.through c agree grants (by simp (config := {decide := true}) only [initOut,nextOut,advanced,reg_advance,changed_pc_reg,reg_put,if_true,if_false]) (by simp (config := {decide := true}) only [initOut,nextOut,advanced,reg_advance,changed_pc_reg,reg_put,if_true,if_false]) (by simp (config := {decide := true}) only [initOut,nextOut,advanced,reg_advance,changed_pc_reg,reg_put,if_true,if_false]) rfl
  have loc : t.pc = (nextOut u).pc := agree.pc.symm
  refine ⟨n,t,step,p.payload.keep c stable same,⟨?_,?_,?_⟩,loc.trans (p.next_pc hi),?_⟩
  all_goals try intro _
  all_goals rw [project agree]
  all_goals simp (config := {decide := true}) only [nextOut,advanced,changed_pc_reg,reg_put,if_true,if_false,p.cursor.src,p.cursor.dst,p.cursor.left,advance_slot,count_dec hi,p.zero]
  all_goals exact advance_slot _ _

end Crypto.Kzg.ExtendedCells.RISCV64
