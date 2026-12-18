import Proofs.BlsXmd.RISCVTagRun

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

variable {d : Context} {q : Plan d} {dst' : Input q q.dst}
  {msg' : Input q q.msg}

noncomputable def Plan.tagCost (p : Plan c) :=
  if p.dst.size ≤ 255 then 3+6*p.dst.size
  else 11+6*p.dst.size+p.cost .dst (17+p.dst.size)+2

theorem TagTrace.bound (h : TagTrace p dst events) : events.length ≤ p.tagCost := by
  cases h with
  | short small => rw [Plan.tagCost,if_pos small,short_length]
  | @long head call big pre hash =>
    obtain ⟨s,_,_,rfl⟩ := pre
    rw [Plan.tagCost,if_neg (by omega)]
    simp only [List.length_append,event_count]
    change 10+(1+6*p.dst.size)+call.length+2 ≤ _
    have := hash.bound
    omega

theorem TagTrace.public (same : SamePublic p q) (reg : dst.region = dst'.region)
    (off : dst.offset = dst'.offset) (l : TagTrace p dst events) (r : TagTrace q dst' trace) :
    events = trace := by
  cases l with
  | short small =>
    cases r with
    | short _ =>
      simp only [shortLog,Input.ptr,reg,off,same.dst,same.base,same.work]
    | long big _ _ => rw [same.dst] at small;omega
  | long big pre hash =>
    rw [same.dst] at big hash
    cases r with
    | short small => omega
    | long _ pre' hash' =>
      obtain ⟨s,pc,data,rfl⟩ := pre
      obtain ⟨t,pc',data',rfl⟩ := pre'
      have eq := hash.public hash' same.image same.base same.sp same.work
      simp only [prefixEvents,pc,pc',data,data',Plan.data,hashedLog,Input.ptr,
        reg,off,same.base,same.dst,same.work,eq]

def BodyTrace (p : Plan c) (msg : Input p p.msg) (dst : Input p p.dst)
    (events : Events) : Prop :=
  ∃ tagLog tagged rest, TagTrace p dst tagLog ∧ TagReady p msg tagged ∧
    ExpansionTrace p msg rest ∧ events = tagLog ++ sealEvents tagged ++ rest

noncomputable def Plan.bodyCost (p : Plan c) := p.tagCost+5+p.expandCost

theorem BodyTrace.bound (h : BodyTrace p msg dst events) : events.length ≤ p.bodyCost := by
  obtain ⟨tagLog,s,rest,front,_,loop,rfl⟩ := h
  rw [List.length_append,List.length_append,Plan.bodyCost]
  exact Nat.add_le_add (Nat.add_le_add_right front.bound 5) loop.bound

theorem BodyTrace.public (same : SamePublic p q)
    (msgReg : msg.region = msg'.region) (msgOff : msg.offset = msg'.offset)
    (dstReg : dst.region = dst'.region) (dstOff : dst.offset = dst'.offset)
    (l : BodyTrace p msg dst events) (r : BodyTrace q msg' dst' trace) :
    events = trace ∧ p.bodyCost = q.bodyCost := by
  obtain ⟨_,s,_,tags,x,body,rfl⟩ := l
  obtain ⟨_,t,_,tags',y,body',rfl⟩ := r
  have eq := TagTrace.public same dstReg dstOff tags tags'
  obtain ⟨rest,cost⟩ := body.public body' same msgReg msgOff
  have finishTag : sealEvents s = sealEvents t := by
    simp only [sealEvents,x.pc,y.pc,x.stable.work,y.stable.work,
      x.size,y.size,tag_size,same.dst,same.base,same.buffer]
  rw [eq,finishTag,rest]
  exact ⟨rfl,by simp only [Plan.bodyCost,Plan.tagCost,same.dst,same.cost,cost]⟩

theorem TagStart.body (r : TagStart p msg dst (c.cpu s)) (lit : Literal p (c.cpu s))
    (loaded : ReadyCode c s) :
    ∃ t log, Path c s log t ∧ Frame p (c.cpu s) (c.cpu t) ∧
      Complete p (c.cpu t) ∧ BodyTrace p msg dst log := by
  obtain ⟨mid,head,tagPath,f,tagReady,tagTrace⟩ := r.run lit loaded
  obtain ⟨finishTag,g,sealed⟩ := tagReady.seal (loaded.keep tagPath).worker_view
  obtain ⟨before,jump,eq⟩ := (loaded.keep tagPath).realize finishTag
  rw [eq] at g sealed
  have first := tagPath.append jump
  obtain ⟨out,tail,last,h,done,trace⟩ := sealed.expand (loaded.keep first)
  exact ⟨out,_,first.append last,(f.trans g).trans h,done,
    head,c.cpu mid,tail,tagTrace,tagReady,trace,rfl⟩

#print axioms TagTrace.bound
#print axioms TagTrace.public
#print axioms BodyTrace.bound
#print axioms BodyTrace.public
#print axioms TagStart.body

end Crypto.BlsXmd.RISCV64
