import Proofs.BlsXmd.RISCVIndex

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

open Crypto.BlsXmd.ARM64 (append_byte trunc_nat read_word)
open EthLib.Cryptography.Bls.HashToCurve (i2osp)

def Plan.indexLog (p : Plan c) : Events :=
  let pc := addr c.base 380
  [[.fetch pc 4],[.fetch (pc+4) 4,.write (p.data+32) .byte],
    [.fetch (pc+8) 2],[.fetch (pc+10) 4],[.fetch (pc+14) 4,.read (p.buf+328) .double]] ++
    copyEvents (addr c.base 398) (addr p.work.base 72) (addr p.work.base 401) p.suffix.size

theorem Plan.index_length (p : Plan c) : p.indexLog.length = 6+6*p.suffix.size := by
  unfold Plan.indexLog
  rw [List.length_append,event_count]
  change 5+(1+6*p.suffix.size) = _
  omega

theorem RoundStart.prepare (h : RoundStart p s i)
    (loaded : c.Ready s) :
    ∃ t, c.Local s p.indexLog t ∧ Frame p s t ∧ BlockReady p t i := by
  obtain ⟨run,f,st⟩ := h.indexed loaded
  obtain ⟨copy,g,ready⟩ := st.copied (loaded.keep run)
  have eq : indexEvents s ++ copyLog false (indexState s) p.suffix.size = p.indexLog := by
    simp only [indexEvents,copyLog,source,Bool.false_eq_true,if_false,h.pc,
      h.stable.work,h.stable.data,st.pc,st.dest]
    erw [st.source]
    rfl
  rw [← eq]
  exact ⟨_,run.append copy,f.trans g,ready⟩

theorem BlockReady.after (r : BlockReady p (c.cpu s) i)
    (run : c.Call s t .block (p.pre i) events) :
    Frame p (c.cpu s) (c.cpu t) ∧ Hashed p (c.cpu t) i := by
  have h := r.stable
  have stable := h.returned run
  obtain ⟨pc,data⟩ := run.returned h
  exact ⟨call_frame h run,⟨stable,r.material.block h run,r.output.hash h run,
    r.active,(kept_reg run 25 (by decide)).trans r.counter,
    (kept_reg run 26 (by decide)).trans r.position⟩,pc,data⟩

theorem RoundStart.hash (r : RoundStart p (c.cpu s) i) (loaded : ReadyCode c s) :
    ∃ t trace, Path c s (p.indexLog ++ trace) t ∧ Frame p (c.cpu s) (c.cpu t) ∧
      Hashed p (c.cpu t) i ∧ HashLog p .block (33+p.suffix.size) trace := by
  obtain ⟨before,step,frame,ready⟩ := r.prepare loaded.worker_view
  obtain ⟨mid,path,eq⟩ := loaded.realize step
  subst before
  obtain ⟨out,log,full,run⟩ := ready.stable.invoke .block (p.fits i) ready.pc
    (count_hash _ (by decide) (by rw [ready.stable.data]; exact ready.cursor)) ready.payload (loaded.keep path)
  obtain ⟨next,done⟩ := ready.after run
  exact ⟨out,log,.append path full,frame.trans next,done,mid,out,p.pre i,run,ready.pc,
    ready.stable,p.pre_size i⟩

#print axioms Plan.index_length
#print axioms RoundStart.prepare
#print axioms BlockReady.after
#print axioms RoundStart.hash

end Crypto.BlsXmd.RISCV64
