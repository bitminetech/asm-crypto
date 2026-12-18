import Proofs.BlsXmd.RISCVPlan
import Proofs.BlsXmd.ARMPacket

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
  {site : HashSite}  {a : ByteArray}

open Crypto.BlsXmd.ARM64 (headerMem header_frame encoded_packet)

def HashSite.count (site : HashSite) (s : CPU) :=
  if site = .dst then s.reg 23#5+17 else s.reg 6#5-s.reg 24#5

def HashSite.dest : HashSite → Addr
  | .dst => 64
  | .seed => 0
  | .block => 32

def HashSite.size (site : HashSite) := if site = .seed then 28 else 30

def packetState (site : HashSite) (s : CPU) : CPU :=
  let n := site.count s
  let b := s.reg 20#5
  let t := ((s.put 29 n).put 10 (b+336)).put 30 (n+24)
  let t := (t.put 30 24).put 11 (b+site.dest)
  {t.write (headerMem s.mem (b+336) n) with pc := addr s.pc site.size}

def packetEvents (site : HashSite) (s : CPU) : Events :=
  let b := s.reg 20#5
  [[.fetch s.pc 4],[.fetch (s.pc+4) 4],[.fetch (s.pc+8) 4],
   [.fetch (s.pc+12) 4,.write (b+336) .double],[.fetch (s.pc+16) 2],
   [.fetch (s.pc+18) 4,.write (b+344) .double],[.fetch (s.pc+22) 4,.write (b+352) .double],
   [.fetch (s.pc+26) (if site = .seed then 2 else 4)]]

theorem packet_step (site : HashSite) (s : CPU) :
    execute site.setup s = packetState site s := by
  cases site <;>
    simp (config := {decide := true}) [execute,packetState,HashSite.setup,HashSite.count,HashSite.dest,
      HashSite.size,headerMem,addr,sd,add,mov,li,ins,lift,Op.step,
      Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
      Instruction.step,Width.store,BitVec.add_assoc]
  all_goals simp [CPU.advance,CPU.put,CPU.write,BitVec.add_assoc]

theorem packet_events (site : HashSite) (s : CPU) :
    observations site.setup s = packetEvents site s := by
  cases site <;>
    simp (config := {decide := true}) [observations,packetEvents,HashSite.setup,sd,add,mov,li,
      ins,lift,Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
      Crypto.RISCV64.Op.accesses,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,BitVec.add_assoc]

def HashSite.link (site : HashSite) (base : Addr) := addr base (site.atPC+4)
def HashSite.entry (site : HashSite) (c : Context) (s : CPU) :=
  {(packetState site s).put 1 (site.link c.base) with pc := c.sha}
def HashSite.events (site : HashSite) (c : Context) (s : CPU) :=
  packetEvents site s ++ [[Access.fetch (addr c.base site.atPC) 4]]

theorem packet_pc (pc : s.pc = addr c.base site.start) :
    (packetState site s).pc = addr c.base site.atPC := by
  change addr s.pc site.size = _
  rw [pc,addr_add]
  cases site <;> rfl

theorem call_step (pc : s.pc = addr c.base site.start) :
    execute [site.call c.image] (packetState site s) = site.entry c s := by
  have target : (packetState site s).pc + BitVec.ofInt 64 (c.image.artifact.shaDelta - site.atPC) =
      c.sha := by
    rw [packet_pc pc,addr,BitVec.add_assoc,← BitVec.ofInt_natCast,← BitVec.ofInt_add]
    rw [show (site.atPC : Int) + (c.image.artifact.shaDelta - site.atPC) =
      c.image.artifact.shaDelta by omega]
    rfl
  have link : (packetState site s).pc+4#64 = site.link c.base := by
    rw [packet_pc pc,HashSite.link,addr,addr,BitVec.ofNat_add,BitVec.add_assoc]
  simp only [execute,List.foldl_cons,List.foldl_nil,HashSite.call,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,HashSite.entry,link,target]

theorem enter_hash (pc : s.pc = addr c.base site.start) (ready : c.Ready s)
    (allowed : Permitted s (packetEvents site s)) :
    c.Local s (site.events c s) (site.entry c s) := by
  have head := fragment (hash_exact c.image site).1 pc ready (packet_step site s)
    (packet_events site s) allowed
  have obs : observations [site.call c.image] (packetState site s) =
      [[Access.fetch (addr c.base site.atPC) 4]] := by
    rw [← packet_pc pc];rfl
  exact head.append (fragment (hash_exact c.image site).2 (packet_pc pc) (ready.keep head)
    (call_step pc) obs (by intro e hit;change e ∈ ([] : List Access) at hit;contradiction))

#print axioms packet_step
#print axioms packet_events
#print axioms packet_pc
#print axioms call_step
#print axioms enter_hash

end Crypto.BlsXmd.RISCV64
