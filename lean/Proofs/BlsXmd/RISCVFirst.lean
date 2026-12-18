import Proofs.BlsXmd.RISCVLoop
import Proofs.BlsXmd.RISCVFillRun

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


def Plan.beginLog (p : Plan c) :=
  p.wordLog true 4 ++ [[.fetch (addr c.base 376) 2],[.fetch (addr c.base 376 + 2) 2]]

def firstState (s : CPU) := ((s.put 25 1).put 26 0).advance 4

theorem first_step (s : CPU) : execute firstBlock s = firstState s := by
  simp (config := {decide := true}) [execute,firstBlock,li,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,firstState]
  simp [show s.reg 0#5 = 0#64 from rfl,CPU.advance,CPU.put,BitVec.add_assoc]

theorem first_events (s : CPU) :
    observations firstBlock s = [[.fetch s.pc 2],[.fetch (s.pc+2) 2]] := by rfl

theorem Seeded.start (r : Seeded p s) (loaded : c.Ready s) :
    ∃ t, c.Local s p.beginLog t ∧ Frame p s t ∧ RoundStart p t 0 := by
  obtain ⟨t,run,f⟩ := r.stable.fill true r.pc loaded _ (Nat.le_refl _)
  have pc : t.pc = addr c.base 376 := f.pc
  have obs := first_events t
  rw [pc] at obs
  have finish := fragment (first_exact c.image).2.2.1 pc (loaded.keep run) (first_step t) obs
    (by intro e hit;change e ∈ ([] : List Access) at hit;contradiction)
  have plain : Plain t (firstState t) := by constructor <;> simp (config := {decide := true}) [firstState]
  have g := f.stable r.stable
  have stable : Stable p (firstState t) := by
    refine ⟨?_,?_,?_,?_,?_,g.rights⟩
    all_goals simp (config := {decide := true}) [firstState,g.stack,g.len,g.work,g.output,g.data]
  have w : Writes s.mem t.mem (addr p.work.base 368) 32 := f.writes
  have cap := p.bound
  have size : 368+32 ≤ p.work.bytes := by omega
  have data : Holds t.mem p.data p.seed := by
    rw [f.mem]
    exact transfer_data r.material.seed p.data 4 p.seed_size (by decide)
  refine ⟨_,run.append finish,f.frame.trans (plain.unchanged rfl),
    ⟨stable,r.material.store w size (by decide),r.output.store w size,rounds_positive _,?_,?_⟩,?_,data⟩
  · simp (config := {decide := true}) [firstState]
  · simp (config := {decide := true}) [firstState,written]
  · change t.pc+4#64 = _
    rw [pc,addr,BitVec.add_assoc];rfl

theorem SamePublic.words {d : Context} {q : Plan d} (h : SamePublic p q) (seed : Bool) (i : Nat) :
    p.wordLog seed i = q.wordLog seed i := by
  induction i with
  | zero => simp only [Plan.wordLog,h.base]
  | succ i ih => simp only [Plan.wordLog,ih,h.base,h.buffer,Plan.data,h.work]

theorem SamePublic.beginLog {d : Context} {q : Plan d} (h : SamePublic p q) :
    p.beginLog = q.beginLog := by simp only [Plan.beginLog,h.words,h.base]

#print axioms first_step
#print axioms first_events
#print axioms Seeded.start
#print axioms SamePublic.words
#print axioms SamePublic.beginLog

end Crypto.BlsXmd.RISCV64
