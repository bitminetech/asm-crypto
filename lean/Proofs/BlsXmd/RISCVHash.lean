import Proofs.BlsXmd.RISCVLocal
import Proofs.BlsXmd.ARMHashResources
import Proofs.HMACSHA256.RISCV64ShaEntry
import Proofs.HMACSHA256.RISCV64ShaTrace
import Proofs.KzgChallenge.RISCVShaSchedule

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


variable {bytes : List (Array UInt8)} {base : Addr} {s t u : CPU} {ops : List Op}
  {events trace : Events} {off i n : Nat} {dst : Bool}

open Crypto.RISCV64 (CallerEntry CallResult FrameResult ImageExecution PermittedPath callCode
  callSteps call_instruction_count callerInput callerOutput callerStack callerImage callBorrow
  BorrowAgreement MemorySchedule memoryEvent accessTrace SamePublicCall)
open Crypto.HMACSHA256.RISCV64 (ShaCode ShaResources establish_sha_entry shaInstructionEvents
  sha_instruction_events_public sha_events_flatten ScopedPermissions)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.Baseline (Region BorrowScope CallAccess)
open Crypto.RISCV64.SailPort
open EthLib.Cryptography.Hash.Sha256 renaming hash → sha

variable {sc : BorrowScope} {a b : ByteArray}

structure HashRun (base : Addr) (s : CPU) (a : ByteArray) (events : Events) (t : CPU) : Prop where
  entry : CallerEntry base s (packet a) (packet a).size
  path : ImageExecution base s (callCode a.size) t
  perms : PermittedPath base s (callCode a.size)
  shape : events = shaInstructionEvents (callCode a.size) s
  result : CallResult s t (packet a)
  frame : FrameResult s t

theorem hash_run (enc : EncodedByteList s.mem (s.reg 10) (packet a))
    (length : a.size < 2^61) (rights : ShaResources base s (packet a).size)
    (code : ShaCode base s.mem) (pc : s.pc = base) (aligned : (s.reg 1).toNat % 2 = 0) :
    ∃ t events, HashRun base s a events t := by
  have bound : (packet a).size < 2^64 := by change 24+a.size < _;omega
  have entry := establish_sha_entry (packet_valid a) (Nat.le_refl _) bound length enc rights code pc aligned
  obtain ⟨out,run,perms,result,frame⟩ := sha_call_path entry
  exact ⟨out,_,entry,run,perms,rfl,result,frame⟩

theorem HashRun.digest (run : HashRun base s a events t) :
    Holds t.mem (s.reg 11) (sha a) := by
  have bound : a.size < 2^61 := run.entry.length
  rw [← digest_eq a bound]
  exact ARM64.vector_bytes _ _ _ run.result.digest

theorem sha_length (code : List Instruction) (s : CPU) :
    (shaInstructionEvents code s).length = code.length := by
  induction code generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [shaInstructionEvents,List.length_cons,ih]

theorem HashRun.count (run : HashRun base s a events t) : events.length = callSteps a.size := by
  rw [run.shape,sha_length,call_instruction_count];rfl

theorem HashRun.public {v : CPU} (l : HashRun base s a events t) (r : HashRun base u b trace v)
    (len : a.size = b.size) (link : s.reg 1 = u.reg 1) (stack : s.reg 2 = u.reg 2)
    (input : s.reg 10 = u.reg 10) (output : s.reg 11 = u.reg 11) : events = trace := by
  have eq : SamePublicCall s u (packet a) (packet b) := by
    refine ⟨⟨l.entry.pc.trans r.entry.pc.symm,?_⟩,len,?_⟩
    · intro k hk
      simp only [Crypto.RISCV64.publicRegs,Crypto.RISCV64.entryPublicRegs,Bool.or_eq_true,
        beq_iff_eq,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at hk
      rcases hk with h0 | h1 | h2 | ha | hb <;> subst k
      · exact (reg_zero s).trans (reg_zero u).symm
      · exact link
      · exact stack
      · exact input
      · exact output
    · unfold Crypto.RISCV64.inputPayload
      have aOffset : s.mem.read64 (s.reg 10 + 8) = 24#64 := l.entry.offsetValue
      have bOffset : u.mem.read64 (u.reg 10 + 8) = 24#64 := r.entry.offsetValue
      rw [aOffset,bOffset]
      exact congrArg (· + 24#64) input
  rw [l.shape,r.shape]
  have result := sha_instruction_events_public base s u (packet a) (packet b) _ _ l.entry r.entry eq
  simpa only [packet] using result

#print axioms hash_run
#print axioms HashRun.digest
#print axioms sha_length
#print axioms HashRun.count
#print axioms HashRun.public

end Crypto.BlsXmd.RISCV64
