import Proofs.BlsXmd.RISCVLoadMem
import Proofs.BlsXmd.RISCVLoadEvents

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

open Crypto.BlsXmd.ARM64 (append_byte read_word)
open EthLib.Cryptography.Bls.HashToCurve (oversizeDstPrefix)
variable {msg : Input p p.msg} {dst : Input p p.dst}


open Crypto.BlsXmd.ARM64 (transfer_frame)

def domainRegion (c : Context) : Region := ⟨addr c.base 32624,17⟩

structure Literal (p : Plan c) (s : CPU) : Prop where
  aligned : (domainRegion c).base.toNat % 8 = 0
  valid : (domainRegion c).Valid
  held : ∀ q, (domainRegion c).Contains q → c.sc.shared q
  apart : (domainRegion c).Disjoint p.work
  data : Holds s.mem (domainRegion c).base oversizeDstPrefix

structure Prefixed (p : Plan c) (msg : Input p p.msg) (dst : Input p p.dst)
    (s : CPU) : Prop extends Intro p msg s where
  pc : s.pc = addr c.base 112
  src : s.reg 22#5 = dst.ptr
  size : s.reg 23#5 = BitVec.ofNat 64 p.dst.size
  count : s.reg 28#5 = BitVec.ofNat 64 p.dst.size
  dest : s.reg 6#5 = addr p.work.base 385
  literal : Holds s.mem p.data oversizeDstPrefix
  data : dst.Encoded s

theorem prefix_frame (s : CPU) :
    Writes s.mem (prefixState s).mem (s.reg 24#5) 17 := by
  rw [prefix_memory]
  exact (transfer_frame s.mem (s.pc+32550) (s.reg 24#5) 2).join
    (Writes.byte _ (addr (s.reg 24#5) (8*2)) _)

theorem TagStart.prefixed (r : TagStart p msg dst s) (big : 255 < p.dst.size)
    (lit : Literal p s) (loaded : c.Ready s) :
    c.Local s (prefixEvents s) (prefixResult s) ∧ Frame p s (prefixResult s) ∧
    Prefixed p msg dst (prefixResult s) := by
  have g := r.stable
  have cap := p.bound
  have pc := r.pc
  rw [Plan.tagPC,if_neg (by omega)] at pc
  have input : s.pc+32550 = (domainRegion c).base := by
    rw [pc,addr,BitVec.add_assoc];rfl
  have read := g.rights.load lit.valid (fun q hit => .inl (lit.held q hit))
  have write := g.rights.store p.window.valid p.window.workHeld
  have a0 : s.mem.canRead (s.pc+32550#64) 8 = true := by
    have grant := read 0 8 (by change _ ≤ 17;decide)
    simpa [pc,addr,domainRegion,BitVec.add_assoc] using grant
  have a1 : s.mem.canRead (s.pc+32558#64) 8 = true := by
    have grant := read 8 8 (by change _ ≤ 17;decide)
    simpa [pc,addr,domainRegion,BitVec.add_assoc] using grant
  have a2 : s.mem.canRead (s.pc+32566#64) 1 = true := by
    have grant := read 16 1 (by change _ ≤ 17;decide)
    simpa [pc,addr,domainRegion,BitVec.add_assoc] using grant
  have a3 : s.mem.canWrite (s.reg 24#5) 8 = true := by
    rw [g.data];exact write 368 8 (by omega)
  have a4 : s.mem.canWrite (s.reg 24#5+8#64) 8 = true := by
    rw [g.data,Plan.data,addr,BitVec.add_assoc];exact write 376 8 (by omega)
  have a5 : s.mem.canWrite (s.reg 24#5+16#64) 1 = true := by
    rw [g.data,Plan.data,addr,BitVec.add_assoc];exact write 384 1 (by omega)


  have permit : Permitted s (prefixEvents s) := by
    intro e hit
    change e ∈ [Access.read (s.pc+32550) .double,.write (s.reg 24#5) .double,
      .read (s.pc+32558) .double,.write (s.reg 24#5+8) .double,.read (s.pc+32566) .byte,
      .write (s.reg 24#5+16) .byte] at hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [Access.permitted,Width.bytes,Bool.and_eq_true,beq_iff_eq]
    · exact ⟨by rw [input];exact lit.aligned,a0⟩
    · exact ⟨by rw [g.data];exact addr_aligned _ 368 p.window.aligned (by decide),a3⟩
    · refine ⟨?_,a1⟩
      have align := addr_aligned _ 8 lit.aligned (by decide)
      rw [← input,addr,BitVec.add_assoc] at align
      exact align
    · exact ⟨by rw [g.data,Plan.data,addr,BitVec.add_assoc]
                exact addr_aligned _ 376 p.window.aligned (by decide),a4⟩
    · exact ⟨Nat.mod_one _,a2⟩
    · exact ⟨Nat.mod_one _,a5⟩
  have second : (s.mem.write64 (s.reg 24#5) (s.mem.read64 (s.pc+32550#64))).read64 (s.pc+32558#64)
      = s.mem.read64 (s.pc+32558#64) := by
    apply read64_eq_of_cells
    intro k
    apply (Writes.word _ _ _).cells
    intro j hj eq
    have mem := caller_region_contains_offset _ lit.valid (8+k.val) (by change _ < 17;omega)
    have dst := part_mem p.window.valid 368 8 (by omega) j hj
    rw [← input,BitVec.ofNat_add,← BitVec.add_assoc,show s.pc+32550+BitVec.ofNat 64 8 = s.pc+32558#64 by rw [BitVec.add_assoc];rfl] at mem
    rw [g.data] at eq
    apply lit.apart _ ⟨mem,?_⟩
    exact eq.symm ▸ dst
  have run := fragment (tag_exact c.image).1 pc loaded (prefix_step s) (prefix_events s) permit
  have mem := prefix_result s (by simpa [BitVec.add_assoc] using second)
  have w : Writes s.mem (prefixResult s).mem (s.reg 24#5) 17 := by
    rw [mem];exact prefix_frame s
  rw [g.data] at w
  have st : Stable p (prefixResult s) := by
    refine ⟨?_,?_,?_,?_,?_,g.rights.keep w⟩
    all_goals apply (prefix_other s _ (by decide) (by decide) (by decide)).trans
    all_goals first | exact g.stack | exact g.len | exact g.work | exact g.output | exact g.data
  have plain : Plain s (prefixResult s) := by
    constructor <;> apply prefix_other <;> decide
  have fit : 368+17 ≤ p.work.bytes := by omega
  have sep : ∀ j < 16, s.pc+32550+16 ≠ addr (s.reg 24#5) j := by
    intro j hj eq
    rw [input,g.data] at eq
    have last := caller_region_contains_offset _ lit.valid 16 (by change 16 < 17;decide)
    have dest := part_mem p.window.valid 368 17 fit j (by omega)
    exact lit.apart _ ⟨last,eq.symm ▸ dest⟩
  have data := prefix_data s (by rw [input];exact lit.data) sep
  rw [← mem,g.data] at data
  refine ⟨run,plain.work (i := 368) w fit,r.toIntro.store st ?_ (i := 368) w fit,
    ?_,?_,?_,?_,?_,data,r.data.store (i := 368) w fit⟩
  · apply prefix_other <;> decide
  · rw [(prefix_cursor s).2.2,pc,addr,BitVec.add_assoc];rfl
  · exact (prefix_other s _ (by decide) (by decide) (by decide)).trans r.src
  · exact (prefix_other s _ (by decide) (by decide) (by decide)).trans r.size
  · exact (prefix_cursor s).2.1.trans r.size
  · rw [(prefix_cursor s).1,g.data,Plan.data,addr,BitVec.add_assoc];rfl

def Plan.longInput (p : Plan c) := oversizeDstPrefix ++ p.dst

theorem Prefixed.copy (r : Prefixed p msg dst s) (loaded : c.Ready s) :
    let t := copied true s p.dst.size
    c.Local s (copyLog true s p.dst.size) t ∧ Frame p s t ∧ Intro p msg t ∧
      t.pc = addr c.base 134 ∧ HashSite.dst.count t = BitVec.ofNat 64 p.longInput.size ∧
      Holds t.mem p.data p.longInput := by
  have fit := p.bound.2
  have small := p.domain.dst
  have args := dst.copy r.stable true r.src r.dest r.count fit
  obtain ⟨path,prev⟩ := c.copy .oversize args r.pc loaded
  change Prefix true s (copied true s p.dst.size) p.dst.size p.dst.size at prev
  have w := prev.frame
  rw [r.dest] at w
  have st := r.stable.copied prev
  have left := w.away (k := 368) r.literal (.inl (by decide)) (by decide) (by omega)
  have right := r.data.copied (dst := true) r.src prev
  rw [r.dest] at right
  refine ⟨path,(copy_plain prev).work w fit,r.toIntro.store st
    (prev.other 9#5 (by decide) (by decide) (by decide) (by decide)) w fit,?_,
    count_dst p.dst ((prev.other 23#5 (by decide) (by decide) (by decide) (by decide)).trans r.size),?_⟩
  · rw [prev.finish,r.pc,addr,BitVec.add_assoc];rfl
  · apply Holds.append left
    rw [addr_add];exact right

#print axioms prefix_frame
#print axioms TagStart.prefixed
#print axioms Prefixed.copy

end Crypto.BlsXmd.RISCV64
