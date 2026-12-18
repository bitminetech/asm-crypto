import Proofs.BlsXmd.RISCVHash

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

open Crypto.RISCV64 (TimingProfile call_access_borrow borrowed_access_safe call_has_return)
open Crypto.ARM64.Imported (caller_region_contains_offset)

structure HashScope (sc : BorrowScope) (base : Addr) (s : CPU) (a : ByteArray) : Prop where
  held : ∀ p, (callBorrow base s (packet a).size).protected p → sc.protected p
  owns : ∀ p, (callBorrow base s (packet a).size).exclusive p → sc.exclusive p

def Allowed (sc : BorrowScope) (events : Events) :=
  ∀ e ∈ events, ∀ x ∈ e, CallAccess sc (memoryEvent x)

theorem HashRun.allowed (h : HashRun base s a events u) (r : HashScope sc base s a) :
    Allowed sc events := by
  intro e hit x hx
  have mem := List.mem_flatten.mpr (show ∃ l ∈ events, x ∈ l from ⟨e,hit,hx⟩)
  rw [h.shape,sha_events_flatten] at mem
  have grant := borrowed_access_safe (message := packet a) h.entry h.path x mem
  exact ⟨fun q g => r.held q (grant.1 q g),fun q g => r.owns q (grant.2.1 q g),grant.2.2⟩

theorem HashRun.scheduled (h : HashRun base s a events u) (r : HashScope sc base s a)
    (place : CallerPlacement base s (packet a).size) (env : MemorySchedule sc.protected)
    (timing : TimingProfile) (tick : Nat) (t : CPU) (agree : BorrowAgreement sc.protected s t)
    {m : Machine} (board : ScalarBoard m) (state : StateAgrees m t) :
    ∃ final out, runScheduled env timing tick m t events.length =
      some (final,out,events.flatten,timing.runCost (callCode a.size) s) ∧
      StateAgrees final out ∧ BorrowAgreement sc.protected u out ∧ SystemRegistersAgree m final := by
  have start : (s.pc-base).toNat ∈ shaStarts := by simpa [h.entry.pc] using sha_entry_boundary
  have code (j : Nat) (hj : j < Crypto.RISCV64.image.size) :
      sc.protected (base+BitVec.ofNat 64 j) :=
    r.held _ (.inl (.inr (caller_region_contains_offset (callerImage base) h.entry.imageValid j hj)))
  have foot (x : Access) (hx : x ∈ accessTrace (callCode a.size) s) : x.Within sc.protected :=
    fun i hi => r.held _ (call_access_borrow (message := packet a) h.entry h.path x hx i hi)
  have data := place.access_trace h.entry
  simp only [packet] at data
  obtain ⟨final,out,run,actual,frame,sys⟩ := run_scheduled_sha h.path h.perms (call_has_return a.size)
    place.imageWindow h.entry.imageAligned place.fetchExecutable data
    start env timing code foot tick t agree board state
  rw [h.shape,sha_length,sha_events_flatten]
  exact ⟨final,out,run,actual,frame,sys⟩

#print axioms HashRun.allowed
#print axioms HashRun.scheduled

end Crypto.BlsXmd.RISCV64
