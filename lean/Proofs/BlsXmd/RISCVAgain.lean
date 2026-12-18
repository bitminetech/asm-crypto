import Proofs.BlsXmd.RISCVIteration
import Proofs.BlsXmd.RISCVPermit
import Proofs.BlsXmd.RISCVOutput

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

theorem Stable.repeat (h : Stable p s) (pc : s.pc = addr c.base 504) (loaded : c.Ready s) :
    c.Local s (repeatEvents s) (repeatState s) ∧ (repeatState s).pc = addr c.base 380 := by
  have r := h.xorRights
  have permit : Permitted s (repeatEvents s) := by
    apply Permitted.append
    · apply Permitted.append
      · intro e hit;change e ∈ ([] : List Access) at hit;contradiction
      · exact h.mix_permitted _ _ (by decide)
    · intro e hit;change e ∈ ([] : List Access) at hit;contradiction
  refine ⟨fragment (loop_exact c.image).1 pc loaded (repeat_step s) (repeat_events r) permit,?_⟩
  simp only [repeatState,jump_pc,mixed_pc r,pc,addr,BitVec.add_assoc]
  rfl

theorem Stable.mixed (h : Stable p s) :
    Stable p (repeatState s) ∧ (repeatState s).reg 26#5 = s.reg 26#5 ∧
    Frame p s (repeatState s) ∧ Writes s.mem (repeatState s).mem (addr p.work.base 368) 32 := by
  have cap := p.bound
  have mix : Mixed (incremented s) (mixedState s) 4 :=
    (mix_run (incremented_rights h.xorRights) 4 (by decide)).1
  have writes : Writes s.mem (repeatState s).mem (addr p.work.base 368) 32 := by
    simp only [repeatState,jump_mem,mix.mem,inc_reg s 24#5 (by decide),h.data]
    exact Writes.words _ _ _ 4
  have reg (r : Reg) (a : r ≠ 5) (b : r ≠ 6) (d : r ≠ 25#5) :
      (repeatState s).reg r = s.reg r :=
    by
    simp only [repeatState,jump_reg,mix.other r a b,inc_reg s r d]
  have plain : Plain s (repeatState s) := by constructor <;> apply reg <;> decide
  refine ⟨?_,reg _ (by decide) (by decide) (by decide),plain.work writes (by omega),writes⟩
  refine ⟨?_,?_,?_,?_,?_,h.rights.keep writes⟩
  all_goals apply (reg _ (by decide) (by decide) (by decide)).trans
  all_goals first | exact h.stack | exact h.len | exact h.work | exact h.output | exact h.data

theorem Written.again (h : Written p s i) (pc : s.pc = p.nextPC i)
    (more : i+1 < rounds p.n) (loaded : c.Ready s) :
    c.Local s (repeatEvents s) (repeatState s) ∧ Frame p s (repeatState s) ∧
    RoundStart p (repeatState s) (i+1) := by
  have g := h.stable
  have pos : s.pc = addr c.base 504 := by rw [pc,Plan.nextPC,if_pos more]
  obtain ⟨path,back⟩ := g.repeat pos loaded
  have left : Holds s.mem (s.reg 20#5) p.seed := by rw [g.work];exact h.material.seed
  have right : Holds s.mem (s.reg 20#5+32#64) (sha (p.pre i)) := by
    rw [g.work,Plan.buf,addr,BitVec.add_assoc]
    exact h.digest
  obtain ⟨data,index⟩ := repeat_data g.xorRights p.seed p.suffix i p.seed_size left right h.counter
  obtain ⟨stable,eq,frame,w⟩ := g.mixed
  have cap := p.bound
  have fit : 368+32 ≤ p.work.bytes := by omega
  rw [g.data] at data
  exact ⟨path,frame,
    ⟨stable,h.material.store w fit (by decide),h.output.store w fit,more,index,eq.trans h.position⟩,
    back,data⟩

#print axioms Stable.repeat
#print axioms Stable.mixed
#print axioms Written.again

end Crypto.BlsXmd.RISCV64
