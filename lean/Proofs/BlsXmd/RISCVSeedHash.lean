import Proofs.BlsXmd.RISCVRoundHash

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

open Crypto.BlsXmd.ARM64 (read_slice)

def Plan.seedBytes (p : Plan c) := seedInput p.msg p.dst p.n

structure Tagged (p : Plan c) (s : CPU) : Prop where
  stable : Stable p s
  output : Published p s.mem 0
  suffix : Holds s.mem (addr p.work.base 72) p.suffix
  count : s.mem.read64 (addr p.work.base 336) = BitVec.ofNat 64 p.suffix.size

structure SeedReady (p : Plan c) (s : CPU) : Prop extends Tagged p s where
  pc : s.pc = addr c.base 318
  payload : Holds s.mem p.data p.seedBytes
  cursor : s.reg 6#5 = addr p.data p.seedBytes.size

structure Seeded (p : Plan c) (s : CPU) : Prop where
  stable : Stable p s
  output : Published p s.mem 0
  material : Material p s.mem
  pc : s.pc = addr c.base 350

theorem SeedReady.after (r : SeedReady p (c.cpu s))
    (run : c.Call s t .seed p.seedBytes events) : Seeded p (c.cpu t) := by
  have stable := r.stable.returned run
  obtain ⟨pc,data⟩ := run.returned r.stable
  have cap := p.bound
  have sf := p.suffix_size
  have keep := call_slice r.stable run
  simp only [HashSite.outOff] at keep
  have valid := p.window.valid
  exact ⟨stable,r.output.hash r.stable run,⟨data,
    r.suffix.slice valid (by omega) (keep _ _ (by omega) (by omega)),
    (read_slice (i := 336) valid (by omega) (keep _ _ (by omega) (by omega))).trans r.count⟩,pc⟩

theorem SeedReady.hash (r : SeedReady p (c.cpu s)) (loaded : ReadyCode c s) :
    ∃ t trace, Path c s trace t ∧ Frame p (c.cpu s) (c.cpu t) ∧
      Seeded p (c.cpu t) ∧ HashLog p .seed p.seedBytes.size trace := by
  obtain ⟨out,log,full,run⟩ := r.stable.invoke .seed ((fits_seed p.domain p.n).monotone p.workspaceFits)
    r.pc (count_hash _ (by decide) (by rw [r.stable.data];exact r.cursor)) r.payload loaded
  exact ⟨out,log,full,call_frame r.stable run,r.after run,s,out,p.seedBytes,run,r.pc,r.stable,rfl⟩

#print axioms SeedReady.after
#print axioms SeedReady.hash

end Crypto.BlsXmd.RISCV64
