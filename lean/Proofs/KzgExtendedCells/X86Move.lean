import Proofs.KzgExtendedCells.X86Cursor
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
open Crypto.Kzg.RootsOfUnity (Prefix)
open Crypto.Kzg.BatchInverse (slot)
open Crypto.X86_64 (Event)

variable {profile : Profile} {base : Val} {s u out : Cpu} {i tick : Nat} (c : Invocation profile base s) (env : Environment c)

include c env in
theorem Transformed.beginLoop
    (p : Transformed profile base s u) :
    ∃ out, Step (c := c) env tick u (initTrace base) out ∧ Loop profile base s out 0 := by
  have h := p.stable
  have path := init_path c p.pc h.live h.fixed
  obtain ⟨m,step,mem⟩ := move c env tick path
  let t := { initOut u with mem := m }
  have live : t.ms = none := h.live
  obtain ⟨stable,same⟩ := h.plain step live mem
  have start : Written (output s) (byteView u.mem) (extended (source s)) 0 := fun j hj => by omega
  have payload : Payload profile base s u 0 := ⟨h,p.roots,p.data,start⟩
  refine ⟨t,step,payload.keep c stable same,⟨?_,?_,?_⟩,?_,by omega,?_⟩
  all_goals simp (config := {decide := true}) only [t,initOut,Regs.get_set_ne,Regs.get_set_same]
  · simpa [slot,regionSlice] using p.copies.vals
  · simpa [slot,regionSlice] using p.copies.dst
  · change u.rip + 6#64 = base + 123#64
    rw [p.pc,BitVec.add_assoc];rfl
  · exact p.stack

include c env in
theorem Loop.issue
    (p : Loop profile base s u i) (hi : i < 8192) :
    ∃ out, Step (c := c) env tick u (encodeTrace base (s.regs.get .rsp - 56#64)) out ∧ Issued profile base s out i := by
  have h := p.payload.stable
  have pos : u.rip = base + 123#64 := by rw [p.pc,position,if_pos hi]
  have path := encode_path c pos h.live p.stack (by simpa using ((c.encoderExecute .wrapper).code 0 (by decide +kernel)).1) h.fixed
  rw [p.stack] at path
  obtain ⟨m,step,mem⟩ := move c env tick path
  let t := {encodeEntry base u with mem := m}
  have sameMem : (encodeEntry base u).mem = u.mem.writeSize .q (childStack s) (base + 134#64) := by
    simp only [encodeEntry,p.stack,childStack,BitVec.sub_sub]
    rfl
  have live : t.ms = none := by simp only [t,encodeEntry,encodeReady,h.live]
  obtain ⟨stable,same,l⟩ := h.through c step live (v := encodeEntry base u) mem _ sameMem
  have sp : t.regs.get .rsp = childStack s := by
    simp [t,encodeEntry,p.stack,childStack,BitVec.sub_sub]
  have ret : t.mem.readSize .q (t.regs.get .rsp) = base + 134#64 := by rw [sp];exact l
  refine ⟨t,step,p.payload.keep c stable same,⟨?_,?_,?_⟩,⟨hi,rfl,live,ret,sp,?_,?_,stable.fixed⟩⟩
  all_goals simp (config := {decide := true}) only [t,encodeEntry,encodeReady,Regs.get_set_ne,Regs.get_set_same]
  all_goals first | exact p.cursor.src | exact p.cursor.dst | exact p.cursor.left | rfl

include c env in
theorem Encoded.advance
    (p : Encoded profile base s u i) (hi : i < 8192) :
    ∃ out, Step (c := c) env tick u (nextTrace base) out ∧ Loop profile base s out (i+1) := by
  have h := p.payload.stable
  have path := next_path c p.pc h.live h.fixed
  obtain ⟨m,step,mem⟩ := move c env tick path
  let t := { nextOut u with mem := m }
  have live : t.ms = none := h.live
  obtain ⟨stable,same⟩ := h.plain step live mem
  refine ⟨t,step,p.payload.keep c stable same,⟨?_,?_,?_⟩,p.next_pc hi,?_,?_⟩
  ·
    change u.regs.get .rbx + 32#64 = _
    rw [p.cursor.src,advance_slot]
  ·
    change u.regs.get .r12 + 32#64 = _
    rw [p.cursor.dst,advance_slot]
  ·
    change u.regs.get .r13 - 1 = _
    rw [p.cursor.left,count_dec hi]
  · intro _

    exact p.zero
  · exact p.stack

end Crypto.Kzg.ExtendedCells.X86_64
