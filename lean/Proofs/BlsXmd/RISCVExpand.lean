import Proofs.BlsXmd.RISCVMessage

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
variable {msg : Input p p.msg} {d : Context} {q : Plan d}
  {msg' : Input q q.msg}

theorem SeedLog.public (l : SeedLog p msg events) (r : SeedLog q msg' trace)
    (same : SamePublic p q) (input : msg.region = msg'.region) (off : msg.offset = msg'.offset) :
    events = trace := by
  obtain ⟨s,t,u,v,w,a,b,f,g,h,rfl⟩ := l
  obtain ⟨s',t',u',v',w',a',b',f',g',h',rfl⟩ := r
  have read : messageEvents t = messageEvents t' := by
    simp only [messageEvents,b.pc,b'.pc,b.register,b'.register,
      same.base,input]
  have copy : copyLog false u p.msg.size = copyLog false u' q.msg.size := by
    simp only [copyLog,source,Bool.false_eq_true,if_false,show (7 : Reg) = 7#5 by rfl,f.pc,f'.pc,
      f.src,f'.src,f.dest,f'.dest,Input.ptr,input,off,same.msg,same.base,same.work]
  have length : putLenEvents v = putLenEvents v' := by
    simp only [putLenEvents,g.pc,g'.pc,g.stable.work,g'.stable.work,
      g.dest,g'.dest,same.base,same.work,same.buffer,same.msg]
  have tail : copyLog false w p.suffix.size = copyLog false w' q.suffix.size := by
    simp only [copyLog,source,Bool.false_eq_true,if_false,show (7 : Reg) = 7#5 by rfl,h.pc,h'.pc,
      h.src,h'.src,h.dest,h'.dest,same.msg,same.suffix,same.work,same.base]
  rw [same.words false 8,read,copy,length,tail]

def ExpansionTrace (p : Plan c) (msg : Input p p.msg)
    (events : Events) : Prop :=
  ∃ head call rest,
    SeedLog p msg head ∧ HashLog p .seed p.seedBytes.size call ∧
    LoopTrace p 0 rest ∧
    events = head ++ call ++ p.beginLog ++ rest

noncomputable def Plan.expandCost (p : Plan c) :=
  47 + 6*p.msg.size + 6*p.suffix.size + p.cost .seed p.seedBytes.size +
    29 + rounds p.n * p.roundCost

theorem ExpansionTrace.bound (h : ExpansionTrace p msg events) :
    events.length ≤ p.expandCost := by
  obtain ⟨head,call,rest,pre,hash,loop,rfl⟩ := h
  have bound := loop.bound
  have size := hash.bound
  have len : (p.beginLog).length = 29 := rfl
  simp only [List.length_append,pre.length,len,Plan.expandCost]
  rw [Nat.sub_zero] at bound
  omega

theorem ExpansionTrace.public (l : ExpansionTrace p msg events) (r : ExpansionTrace q msg' trace)
    (same : SamePublic p q) (input : msg.region = msg'.region) (off : msg.offset = msg'.offset) :
    events = trace ∧ p.expandCost = q.expandCost := by
  obtain ⟨_,_,_,head,hash,loop,rfl⟩ := l
  obtain ⟨_,_,_,head',hash',loop',rfl⟩ := r
  have len : p.seedBytes.size = q.seedBytes.size := by rw [p.packet_size,q.packet_size,same.msg,same.suffix]
  rw [len] at hash
  rw [head.public head' same input off,hash.public hash' same.image same.base same.sp same.work,
    same.beginLog,LoopTrace.public same loop loop']
  exact ⟨rfl,by rw [Plan.expandCost,Plan.expandCost,same.msg,same.suffix,same.cost,len,same.n,
    same.round_bound]⟩

theorem Sealed.expand (r : Sealed p msg (c.cpu s)) (loaded : ReadyCode c s) :
    ∃ out log, Path c s log out ∧ Frame p (c.cpu s) (c.cpu out) ∧
      Complete p (c.cpu out) ∧ ExpansionTrace p msg log := by
  obtain ⟨mid,head,run,f,ready,log⟩ := r.prepare loaded.worker_view
  obtain ⟨before,pre,eq⟩ := loaded.realize run
  subst mid
  obtain ⟨seeded,call,hash,g,seed,hashTrace⟩ := ready.hash (loaded.keep pre)
  have first := pre.append hash
  obtain ⟨_,begin,k,start⟩ := seed.start (loaded.keep first).worker_view
  obtain ⟨init,step,seen⟩ := (loaded.keep first).realize begin
  rw [seen] at k start
  have path := first.append step
  obtain ⟨out,tail,loop,last,done,loopTrace⟩ := start.finish (loaded.keep path)
  exact ⟨out,_,path.append loop,((f.trans g).trans k).trans last,done,
    head,call,tail,log,hashTrace,loopTrace,rfl⟩

#print axioms SeedLog.public
#print axioms ExpansionTrace.bound
#print axioms ExpansionTrace.public
#print axioms Sealed.expand

end Crypto.BlsXmd.RISCV64
