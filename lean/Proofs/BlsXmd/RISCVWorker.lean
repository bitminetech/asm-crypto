import Proofs.BlsXmd.RISCVExit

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

open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlots FrameSlot HmacRoutine
  enteredFrame_memory enteredFrame_reg enteredFrame_pc enteredFrame_sp restoredFrame_memory
  returned_other_register epilogue_restores prologueEvents epilogueEvents spillEvents
  runOps runOpsEvents enter_events return_events enter_frame return_frame runRange
  entered_decoded returned_decoded)
structure WorkerPost (p : Plan c) (s t : CPU) : Prop where
  output : EncodedByteList t.mem p.uniform.base (outputList p.uniform.bytes p.msg p.dst p.n)
  returned : t.pc = s.reg 1#5
  success : t.reg 10#5 = 0#64
  abi : ABI s t
  rights : Rights c.sc t.mem
  unchanged : ∀ r : Region, r.Disjoint p.save → r.Disjoint (stackRegion p.sp 480) →
    r.Disjoint p.work → r.Disjoint p.uniform → Same s.mem t.mem r

theorem Enter.finish (r : Enter p msg dst s) (f : Frame p (start s) t) (h : Complete p t) :
    WorkerPost p s (restoredFrame .key (zeroStatus t)) := by
  obtain ⟨abi,link,ok⟩ := r.restored f h.stable
  have mem : (restoredFrame .key (zeroStatus t)).mem = t.mem := restoredFrame_memory .key (zeroStatus t)
  refine ⟨?_,link,ok,abi,?_,?_⟩
  · rw [mem];exact h.encoded
  · rw [mem];exact h.stable.rights
  · intro z a b d e
    rw [mem]
    have eq := r.save_writes.apart (w := p.save) p.saves (by change 0+104 ≤ 112;decide) a
    exact eq.trans (f.away z b d e)

def WorkerTrace (p : Plan c) (msg : Input p p.msg) (dst : Input p p.dst)
    (s : CPU) (events : Events) : Prop :=
  ∃ body, BodyTrace p msg dst body ∧
    events = (enterEvents s ++ body) ++ exitEvents c p.sp

noncomputable def Plan.workerCost (p : Plan c) := 27+p.bodyCost+16

theorem WorkerTrace.bound (h : WorkerTrace p msg dst s events) :
    events.length ≤ p.workerCost := by
  obtain ⟨body,tr,rfl⟩ := h
  rw [List.length_append,List.length_append,Plan.workerCost]
  change 27+body.length+16 ≤ _
  exact Nat.add_le_add_right (Nat.add_le_add_left tr.bound _) _

theorem Enter.worker (r : Enter p msg dst (c.cpu s)) (loaded : ReadyCode c s) :
    ∃ t log, Path c s log t ∧ WorkerPost p (c.cpu s) (c.cpu t) ∧
      WorkerTrace p msg dst (c.cpu s) log := by
  obtain ⟨first,head,f,tag,literal⟩ := r.enter loaded
  obtain ⟨last,body,middle,g,done,tr⟩ := tag.body literal (loaded.keep head)
  have path := head.append middle
  have frame := f.trans g
  have ret := done.leave r.held (loaded.keep path).worker_view
  obtain ⟨out,tail,eq⟩ := (loaded.keep path).realize ret
  refine ⟨out,_,path.append tail,?_,body,tr,rfl⟩
  rw [← eq];exact r.finish frame done

variable {d : Context} {q : Plan d} {dst' : Input q q.dst}
  {msg' : Input q q.msg}

theorem Enter.boundArgs (r : Enter p msg dst s) (loaded : c.Ready s) :
    BoundArgs p msg dst (argState (start s)) := by
  have pc : s.pc = addr c.base 0 := by rw [r.pc];simp [addr]
  have init := fragment (entry_exact c.image).1 pc loaded (save_step _) (save_events _)
    (save_permit r.access r.held r.stack)
  exact (r.saved.bind (loaded.keep init)).2.2

structure WorkerPublic (lhsmsg : Input p p.msg) (lhsdst : Input p p.dst) (s : CPU)
    (msg' : Input q q.msg) (dst' : Input q q.dst) (t : CPU) : Prop extends SamePublic p q where
  msgReg : lhsmsg.region = msg'.region
  msgOff : lhsmsg.offset = msg'.offset
  dstReg : lhsdst.region = dst'.region
  dstOff : lhsdst.offset = dst'.offset
  link : s.reg 11#5 = t.reg 11#5
  length : s.reg 12#5 = t.reg 12#5

theorem WorkerPublic.enter (same : WorkerPublic msg dst s msg' dst' t)
    (l : Enter p msg dst s) (r : Enter q msg' dst' t)
    (a : c.Ready s) (b : d.Ready t) :
    enterEvents s = enterEvents t := by
  have sp : s.reg 2#5 = t.reg 2#5 := by
    rw [← BitVec.sub_add_cancel (s.reg 2#5) 112#64,← BitVec.sub_add_cancel (t.reg 2#5) 112#64,
      l.stack,r.stack,same.sp]
  have len : (start s).reg 12#5 = (start t).reg 12#5  := by
    rw [start,start,enteredFrame_reg _ _ _ (by decide),enteredFrame_reg _ _ _ (by decide)]
    exact same.length
  have x := l.boundArgs a
  have y := r.boundArgs b
  simp only [enterEvents,l.pc,r.pc,sp,argEvents,l.saved.pc,r.saved.pc,
    l.saved.outReg,r.saved.outReg,len,tagTestEvents,x.pc,y.pc,x.dstReg,y.dstReg,
    same.base,same.uniform,same.dstReg]

theorem WorkerTrace.public (same : WorkerPublic msg dst s msg' dst' t)
    (l : Enter p msg dst s) (r : Enter q msg' dst' t)
    (a : c.Ready s) (b : d.Ready t)
    (left : WorkerTrace p msg dst s events) (right : WorkerTrace q msg' dst' t trace) :
    events = trace ∧ p.workerCost = q.workerCost := by
  obtain ⟨_,body,rfl⟩ := left
  obtain ⟨_,rest,rfl⟩ := right
  obtain ⟨eq,cost⟩ := BodyTrace.public same.toSamePublic same.msgReg same.msgOff same.dstReg
    same.dstOff body rest
  simp only [same.enter l r a b,eq,exitEvents,same.base,same.sp,Plan.workerCost,cost,
    and_self]

#print axioms Enter.finish
#print axioms WorkerTrace.bound
#print axioms Enter.worker
#print axioms Enter.boundArgs
#print axioms WorkerPublic.enter
#print axioms WorkerTrace.public

end Crypto.BlsXmd.RISCV64
