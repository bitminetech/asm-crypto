import Proofs.BlsXmd.RISCVInput

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
namespace Crypto.BlsXmd.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access Instruction Width Branch Memory)
open Crypto.Poly1305.RISCV64 (Op checkFragment fragment_replay Replay execute CodeGrants
  loaded DataGrants)
open Crypto.HMACSHA256.RISCV64 (enterCode returnCode enteredFrame restoredFrame)

open Crypto.Poly1305.RISCV64 (observations dataEvents data_grants_of_events)
open Crypto.RISCV64 (reg_zero reg_put reg_write memory_write pc_write reg_advance pc_advance)
open Crypto.BlsXmd.ARM64 (addr addr_add addr_ne addr_succ Writes Holds)
open Crypto.ARM64.Imported (canRead_write8 canWrite_write8 perm_write8 cells_write8_outside read8_write8)


open Crypto.RISCV64 (CallerEntry CallResult FrameResult ImageExecution PermittedPath callCode
  callSteps call_instruction_count callerInput callerOutput callerStack callerImage callBorrow
  BorrowAgreement MemorySchedule memoryEvent accessTrace SamePublicCall)
open Crypto.HMACSHA256.RISCV64 (ShaCode ShaResources establish_sha_entry shaInstructionEvents
  sha_instruction_events_public sha_events_flatten ScopedPermissions)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.Baseline (Region BorrowScope CallAccess)
open Crypto.RISCV64.SailPort
open EthLib.Cryptography.Hash.Sha256 renaming hash → sha

open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_pc view_register restrictMem restricted_scope
  restricted_read64 restricted_read8 restricted_read restricted_write restricted_exec)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset canExec_cells_eq read8_of_cell allPerm_true_iff)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.Kzg.Challenge.RISCV64 (restore_replay)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice regionSlice_inside
  regionSlice_valid regionSlices_disjoint)
open Crypto.BlsXmd.ARM64 (part_mem part_byte Same)

open Crypto.BlsXmd.ARM64 (addr_aligned)
open Crypto.RISCV64 (entryStack)



variable {c : Context} {p : Plan c} {s t u : CPU} {i j n : Nat} {dst : Bool}
  {site : HashSite} {events trace : Events} {a : ByteArray}

open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canRead writeWords_canWrite
  writeWords_outside writeWords_byte read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.Poly1305.RISCV64 (execute_append observations_append)

open Crypto.BlsXmd.ARM64 (transfer transfer_data read_slice)
variable {seed : Bool}


open Crypto.BlsXmd.ARM64 (zeroBlock withLength length_size triple_frame triple_data trunc_nat)
open Crypto.Reference (ByteList)
structure Measured (p : Plan c) (s : CPU) : Prop extends Tagged p s where
  pc : s.pc = addr c.base 296
  dest : s.reg 6#5 = addr p.work.base (435+p.msg.size)
  src : s.reg 7#5 = addr p.work.base 72
  total : s.reg 28#5 = BitVec.ofNat 64 p.suffix.size
  data : Holds s.mem p.data (withLength p.msg p.n)

structure Message (p : Plan c) (s : CPU) : Prop extends Tagged p s where
  pc : s.pc = addr c.base 270
  dest : s.reg 6#5 = addr p.work.base (432+p.msg.size)
  data : Holds s.mem p.data (zeroBlock ++ p.msg)

theorem Message.length (r : Message p s) (loaded : c.Ready s) :
    c.Local s (putLenEvents s) (putLenState s) ∧ Frame p s (putLenState s) ∧
    Measured p (putLenState s) := by
  have h := r.stable
  have room := p.bound
  have write := h.rights.store p.window.valid p.window.workHeld
  have a := write (432+p.msg.size) 1 (by omega)
  rw [← r.dest] at a
  have b : s.mem.canWrite (s.reg 6#5+1#64) 1 = true := by
    rw [r.dest]
    change s.mem.canWrite (addr (addr p.work.base (432+p.msg.size)) 1) 1 = true
    rw [addr_add];exact write _ 1 (by omega)
  have d : s.mem.canWrite (s.reg 6#5+2#64) 1 = true := by
    rw [r.dest]
    change s.mem.canWrite (addr (addr p.work.base (432+p.msg.size)) 2) 1 = true
    rw [addr_add];exact write _ 1 (by omega)
  have count : s.reg 20#5+328#64 = addr p.work.base 336 := by
    rw [h.work,Plan.buf,addr,BitVec.add_assoc];rfl
  have read := h.rights.load p.window.valid (fun q hit => .inr (p.window.workHeld q hit)) 336 8 (by omega)
  rw [← count] at read
  have permit : Permitted s (putLenEvents s) := by
    intro e hit
    change e ∈ [Access.write (s.reg 6#5) .byte,.write (s.reg 6#5+1) .byte,
      .write (s.reg 6#5+2) .byte,.read (s.reg 20#5+328) .double] at hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl
    · simpa [Access.permitted,Width.bytes,Nat.mod_one] using a
    · simpa [Access.permitted,Width.bytes,Nat.mod_one] using b
    · simpa [Access.permitted,Width.bytes,Nat.mod_one] using d
    · simp only [Access.permitted,Width.bytes,Bool.and_eq_true,beq_iff_eq]
      exact ⟨by erw [count];exact addr_aligned _ 336 p.window.aligned (by decide),read⟩
  have path := fragment (seed_exact c.image).2.2.2 r.pc loaded (putLen_step s) (putLen_events s) permit
  have plain : Plain s (putLenState s) := by
    constructor <;> simp (config := {decide := true}) [putLenState]
  have w := (put_length s p.n p.length h.len).1
  rw [r.dest] at w
  have fit : 432+p.msg.size+3 ≤ p.work.bytes := by omega
  have st : Stable p (putLenState s)  := by
    refine ⟨?_,?_,?_,?_,?_,h.rights.keep w⟩
    all_goals simp (config := {decide := true}) [putLenState,h.stack,h.len,h.work,h.output,h.data]
  have tagged := r.toTagged.store st w (by omega) fit
  refine ⟨path,plain.work w fit,tagged,?_,?_,?_,?_,?_⟩
  · change s.pc+26 = _
    rw [r.pc,addr,BitVec.add_assoc];rfl
  · simp (config := {decide := true}) only [putLenState,reg_advance,reg_put,if_true,if_false]
    change addr (s.reg 6#5) 3 = _
    rw [r.dest,addr_add,show 432+p.msg.size+3 = 435+p.msg.size by omega]
  · simp (config := {decide := true}) only [putLenState,reg_advance,reg_put,if_true,if_false]
    rw [h.work,Plan.buf,addr,BitVec.add_assoc];rfl
  · simp (config := {decide := true}) only [putLenState,reg_advance,reg_put,if_true,if_false]
    change (putLenState s).mem.read64 (s.reg 20#5+328#64) = _
    rw [count];exact tagged.count
  · have bound := p.domain.msg
    apply length_data s p.msg p.data p.n p.length (by omega) h.len _ r.data
    rw [r.dest,p.data_plus,show 368+(64+p.msg.size) = 432+p.msg.size by omega]

theorem Measured.seal (r : Measured p s) (loaded : c.Ready s) :
    let t := copied false s p.suffix.size
    c.Local s (copyLog false s p.suffix.size) t ∧ Frame p s t ∧ SeedReady p t := by
  have len := p.suffix_size
  have room := p.bound
  have cap := p.domain.msg
  have fit : 435+p.msg.size+p.suffix.size ≤ p.work.bytes := by omega
  have args := r.stable.copy_suffix r.src r.dest r.total (by omega) fit
  obtain ⟨path,prev⟩ := c.copy .seed args r.pc loaded
  change Prefix false s (copied false s p.suffix.size) p.suffix.size p.suffix.size at prev
  have w := prev.frame
  rw [r.dest] at w
  have g := r.toTagged.store (r.stable.copied prev) w (by omega) fit
  refine ⟨path,(copy_plain prev).work w fit,g,?_,?_,?_⟩
  · rw [prev.finish,r.pc,addr,BitVec.add_assoc];rfl
  · have sz := length_size p.msg p.n
    have left := w.away (k := 368) r.data (by omega) (by omega) (by omega)
    have right := prev.copy (a := p.suffix) (by
      change Holds s.mem (s.reg 7#5) _
      rw [r.src];exact r.suffix)
    rw [r.dest] at right
    rw [p.seed_eq]
    apply Holds.append left
    rw [sz,addr_add,show 368+(67+p.msg.size) = 435+p.msg.size by omega]
    exact right
  · rw [prev.dest,toAddr,r.dest,addr_add,p.packet_size,p.data_plus]
    congr 1
    omega

#print axioms Message.length
#print axioms Measured.seal

end Crypto.BlsXmd.RISCV64
