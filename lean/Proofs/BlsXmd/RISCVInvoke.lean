import Proofs.BlsXmd.RISCVHeader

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

open Crypto.BlsXmd.ARM64 (headerMem header_frame encoded_packet)
open Crypto.ARM64.Imported (address_delta)

theorem packet_permitted (h : Stable p s) (site : HashSite) :
    Permitted s (packetEvents site s) := by
  have cap := p.bound
  have stores := h.rights.store p.window.valid p.window.workHeld
  have word (k : Nat) (fits : k ≤ 352) (multiple : k % 8 = 0) :
      (Access.write (addr (s.reg 20#5) k) .double).permitted s.mem = true := by
    rw [h.work,Plan.buf,addr_add]
    have align := addr_aligned _ (8+k) p.window.aligned (by omega)
    simp only [Access.permitted,Width.bytes,Bool.and_eq_true,beq_iff_eq]
    exact ⟨align,stores (8+k) 8 (by omega)⟩
  intro e hit
  change e ∈ [Access.write (s.reg 20#5+336) .double,.write (s.reg 20#5+344) .double,
    .write (s.reg 20#5+352) .double] at hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl | rfl
  · exact word 336 (by decide) (by decide)
  · exact word 344 (by decide) (by decide)
  · exact word 352 (by decide) (by decide)

theorem entry_mem (c : Context) (site : HashSite) (s : CPU) :
    (site.entry c s).mem = headerMem s.mem (s.reg 20#5+336) (site.count s) := rfl

theorem entry_fields (h : Stable p s) (site : HashSite) :
    (site.entry c s).reg 1 = site.link c.base ∧ (site.entry c s).reg 2 = p.sp ∧
    (site.entry c s).reg 10 = addr p.work.base 344 ∧
    (site.entry c s).reg 11 = addr p.work.base site.outOff := by
  have eq (r : Reg) : (site.entry c s).reg r =
      (((((s.put 29 (site.count s)).put 10 (s.reg 20#5+336)).put 30 (site.count s+24)).put
        30 24).put 11 (s.reg 20#5+site.dest) |>.put 1 (site.link c.base)).reg r := rfl
  simp (config := {decide := true}) [eq,h.stack,h.work,Plan.buf,addr,BitVec.add_assoc]
  cases site <;> rfl

theorem call_header (h : Stable p s) (site : HashSite) :
    Writes s.mem (site.entry c s).mem (addr p.work.base 344) 24 := by
  rw [entry_mem,h.work,Plan.buf,addr,BitVec.add_assoc]
  exact header_frame _ _ _

structure Called (c : Context) (s t : CPU) (site : HashSite) (a : ByteArray)
    (events : Events) : Prop where
  observed : ∃ entry log, site.entry c (c.cpu s) = c.cpu entry ∧ HashRun c.sha entry a log t ∧
    events = site.events c (c.cpu s) ++ log

abbrev Context.Call (c : Context) := Called c

theorem Stable.invoke (h : Stable p (c.cpu s)) (site : HashSite)
    (fit : Fits p.work.bytes a) (pc : (c.cpu s).pc = addr c.base site.start)
    (count : site.count (c.cpu s) = BitVec.ofNat 64 a.size)
    (data : Holds (c.cpu s).mem p.data a) (code : ReadyCode c s) :
    ∃ out log, Path c s log out ∧ c.Call s out site a log := by
  have head := enter_hash pc code.worker_view (packet_permitted h site)
  obtain ⟨entry,ran,eq⟩ := code.realize head
  obtain ⟨link,stack,input,output⟩ := entry_fields h site
  have linkOK : (site.link c.base).toNat % 2 = 0 := by
    have even : c.base.toNat % 2 = 0 := code.worker.align
    have pos : (site.atPC+4)%2 = 0 := by cases site <;> decide
    rw [HashSite.link,addr,BitVec.toNat_add,BitVec.toNat_ofNat];omega
  have rights := h.rights.keep (call_header h site)
  have encoded : EncodedByteList (site.entry c (c.cpu s)).mem (addr p.work.base 344) (packet a) := by
    rw [entry_mem,h.work,Plan.buf,addr,BitVec.add_assoc,count]
    exact encoded_packet _ _ a fit.bounded (by rw [addr,BitVec.add_assoc];exact data)
  rw [eq] at link stack input output rights encoded
  have a1 : entry.reg 10 = addr p.work.base 344 := input
  have prepared : Prepared c p.sp p.work entry site a :=
    ⟨fit,stack,a1,output,by rw [a1];exact encoded,
     (congrArg CPU.pc eq).symm,by rw [show entry.reg 1 = _ from link];exact linkOK,rights⟩
  obtain ⟨out,log,path,hash⟩ := prepared.invoke p.window (code.keep ran)
  exact ⟨out,_,ran.append path,⟨entry,log,eq,hash,rfl⟩⟩

theorem count_dst (d : ByteArray) (size : s.reg 23#5 = BitVec.ofNat 64 d.size) :
    HashSite.dst.count s =
      BitVec.ofNat 64 (EthLib.Cryptography.Bls.HashToCurve.oversizeDstPrefix ++ d).size := by
  rw [HashSite.count,if_pos rfl,size,oversize_size,BitVec.ofNat_add,BitVec.add_comm]
  rfl

theorem count_hash (site : HashSite) (payload : site ≠ .dst)
    (p : s.reg 6#5 = addr (s.reg 24#5) a.size) :
    site.count s = BitVec.ofNat 64 a.size := by
  cases site with
  | dst => contradiction
  | seed | block => simp [HashSite.count,p,addr,address_delta]

#print axioms packet_permitted
#print axioms entry_mem
#print axioms entry_fields
#print axioms call_header
#print axioms Stable.invoke
#print axioms count_dst
#print axioms count_hash

end Crypto.BlsXmd.RISCV64
