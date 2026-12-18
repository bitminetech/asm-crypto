import Proofs.BlsXmd.RISCVArguments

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


open Crypto.HMACSHA256.ARM64 (writeWords_word)
structure Arguments (p : Plan c) (msg : Input p p.msg) (dst : Input p p.dst)
    (s : CPU) : Prop where
  pc : s.pc = addr c.base 28
  sp : s.reg 2#5 = p.sp
  access : Rights c.sc s.mem
  msgReg : s.reg 10#5 = msg.region.base
  dstReg : s.reg 11#5 = dst.region.base
  workReg : s.reg 13#5 = p.work.base
  outReg : s.reg 14#5 = p.uniform.base
  message : msg.Encoded s
  tag : dst.Encoded s
  aligned : (s.reg 12#5).toNat % 8 = 0
  lengthRead : s.mem.canRead (s.reg 12#5) 8 = true
  length : s.mem.read64 (s.reg 12#5) = BitVec.ofNat 64 p.n
  size : s.mem.read64 p.uniform.base = BitVec.ofNat 64 p.uniform.bytes
  literal : Literal p s
  literalAway : (domainRegion c).Disjoint p.uniform

def outFields (n : Nat) (i : Nat) := if i = 0 then 24#64 else BitVec.ofNat 64 n

theorem Arguments.mem (r : Arguments p msg dst s) :
    (argState s).mem = writeWords s.mem (addr p.uniform.base 8) (outFields p.n) 2 := by
  simp only [argState,CPU.advance,CPU.write,r.outReg,r.length]
  simp [writeWords,outFields,addr,BitVec.add_assoc]

theorem Arguments.publish (r : Arguments p msg dst s) :
    Writes s.mem (argState s).mem (addr p.uniform.base 8) 16 ∧ Published p (argState s).mem 0 := by
  rw [r.mem]
  have w := Writes.words s.mem (addr p.uniform.base 8) (outFields p.n) 2
  have eq := w.word_away (k := 0) (.inl (by decide)) (by decide) (by decide)
  simp only [addr,BitVec.add_zero] at eq
  have word := writeWords_word s.mem (addr p.uniform.base 8) (outFields p.n) 2
  refine ⟨w,eq.trans r.size,?_,?_,?_⟩
  · simpa [outFields,addr] using word 0 (by decide) (by decide)
  · simpa [outFields,addr,BitVec.add_assoc] using word 1 (by decide) (by decide)
  · intro j
    have : j.val < 0 := j.isLt
    omega

structure BoundArgs (p : Plan c) (msg : Input p p.msg) (dst : Input p p.dst) (s : CPU) : Prop where
  pc : s.pc = addr c.base 52
  sp : s.reg 2#5 = p.sp
  access : Rights c.sc s.mem
  msgReg : s.reg 9#5 = msg.region.base
  dstReg : s.reg 11#5 = dst.region.base
  length : s.reg 19#5 = BitVec.ofNat 64 p.n
  buf : s.reg 20#5 = p.buf
  output : s.reg 21#5 = p.out
  message : msg.Encoded s
  tag : dst.Encoded s
  header : Published p s.mem 0
  literal : Literal p s

theorem Arguments.bind (r : Arguments p msg dst s) (loaded : c.Ready s) :
    c.Local s (argEvents s) (argState s) ∧ Frame p s (argState s) ∧ BoundArgs p msg dst (argState s) := by
  have write := r.access.store p.valid p.outputHeld
  have room := p.capacity
  have a := write 8 8 (by omega)
  have b := write 16 8 (by omega)
  have out := r.outReg
  rw [← out] at a b
  have permit : Permitted s (argEvents s) := by
    intro e hit
    change e ∈ [Access.read (s.reg 12#5) .double,.write (s.reg 14#5+8) .double,
      .write (s.reg 14#5+16) .double] at hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl | rfl
    all_goals simp only [Access.permitted,Width.bytes,Bool.and_eq_true,beq_iff_eq]
    · exact ⟨r.aligned,r.lengthRead⟩
    · exact ⟨by rw [out];exact addr_aligned _ 8 p.aligned (by decide),a⟩
    · exact ⟨by rw [out];exact addr_aligned _ 16 p.aligned (by decide),b⟩
  have path := fragment (entry_exact c.image).2.1 r.pc loaded (arg_step s) (arg_events s) permit
  have plain : Plain s (argState s) := by constructor <;> simp (config := {decide := true}) [argState]
  obtain ⟨w,header⟩ := r.publish
  have fit : 8+16 ≤ p.uniform.bytes := by omega
  have keep := w.apart p.valid fit r.literalAway
  have lit : Literal p (argState s) := by
    have data := r.literal.data
    have stayed := keep.bytes (i := 0) r.literal.valid (a := oversizeDstPrefix)
      (by simpa [addr] using data) (by change 0+17 ≤ 17;decide)
    exact ⟨r.literal.aligned,r.literal.valid,r.literal.held,r.literal.apart,by simpa [addr] using stayed⟩
  refine ⟨path,plain.out w fit,?_,?_,r.access.keep w,?_,?_,?_,?_,?_,
    r.message.keep (w.apart p.valid fit msg.uniform),r.tag.keep (w.apart p.valid fit dst.uniform),
    header,lit⟩
  · change s.pc+24 = _
    rw [r.pc,addr,BitVec.add_assoc];rfl
  all_goals simp (config := {decide := true}) [argState,r.sp,r.msgReg,r.dstReg,r.length,r.workReg,
    out,Plan.buf,Plan.out,addr]

theorem BoundArgs.branch (r : BoundArgs p msg dst s) : tagEnd s = p.tagPC := by
  have count : s.mem.read64 (dst.region.base+16) = BitVec.ofNat 64 p.dst.size := r.tag.count
  have dom := p.domain.dst
  rw [tagEnd,r.dstReg,count,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),r.pc,addr,
    BitVec.add_assoc,Plan.tagPC]
  split <;> rfl

theorem BoundArgs.test (r : BoundArgs p msg dst s) (loaded : c.Ready s) :
    c.Local s (tagTestEvents s) (tagTestState s) ∧ Frame p s (tagTestState s) ∧
    TagStart p msg dst (tagTestState s) ∧ Literal p (tagTestState s) := by
  obtain ⟨a,b⟩ := dst.words r.access
  rw [← r.dstReg] at a b
  have permit : Permitted s (tagTestEvents s) := by
    intro e hit
    change e ∈ [Access.read (s.reg 11#5+8) .double,.read (s.reg 11#5+16) .double] at hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl
    all_goals simp only [Access.permitted,Width.bytes,Bool.and_eq_true,beq_iff_eq]
    · exact ⟨by rw [r.dstReg];exact addr_aligned _ 8 dst.aligned (by decide),a⟩
    · exact ⟨by rw [r.dstReg];exact addr_aligned _ 16 dst.aligned (by decide),b⟩
  have path := fragment (entry_exact c.image).2.2 r.pc loaded (tagTest_step s) (tagTest_events s) permit
  have plain : Plain s (tagTestState s) := by
    constructor <;> simp (config := {decide := true}) [tagTestState,setPc_reg,tagRegs]
  have st : Stable p (tagTestState s) := by
    refine ⟨?_,?_,?_,?_,?_,r.access⟩
    all_goals simp (config := {decide := true}) [tagTestState,setPc_reg,tagRegs,r.sp,r.length,
      r.buf,r.output,Plan.buf,Plan.data,addr,BitVec.add_assoc]
  have enc : EncodedByteList s.mem dst.region.base dst.list := r.tag
  refine ⟨path,plain.unchanged rfl,⟨⟨st,r.header,?_,r.message⟩,r.branch,?_,?_,r.tag⟩,
    ⟨r.literal.aligned,r.literal.valid,r.literal.held,r.literal.apart,r.literal.data⟩⟩
  · simp (config := {decide := true}) [tagTestState,setPc_reg,tagRegs,r.msgReg]
  · simp (config := {decide := true}) only [tagTestState,setPc_reg,tagRegs,reg_put,if_true,if_false]
    erw [BitVec.add_comm,r.dstReg,enc.offset];rfl
  · simp (config := {decide := true}) only [tagTestState,setPc_reg,tagRegs,reg_put,if_true,if_false]
    rw [r.dstReg];exact enc.count

#print axioms Arguments.mem
#print axioms Arguments.publish
#print axioms Arguments.bind
#print axioms BoundArgs.branch
#print axioms BoundArgs.test

end Crypto.BlsXmd.RISCV64
