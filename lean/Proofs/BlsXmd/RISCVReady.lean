import Proofs.BlsXmd.RISCVSchedule
import Proofs.BlsXmd.ARMWindow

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
abbrev Rights := Crypto.BlsXmd.ARM64.Access

variable {c : Context} {w : Region} {sp : Addr} {site : HashSite}

structure Retained (m t : Memory) : Prop where
  perm : ∀ q, t.perm q = m.perm q
  read : ∀ q n, m.canRead q n = true → t.canRead q n = true
  write : ∀ q n, t.canWrite q n = m.canWrite q n

theorem Retained.trans {m t u : Memory} (h : Retained m t) (k : Retained t u) : Retained m u :=
  ⟨fun q => (k.perm q).trans (h.perm q),fun q n g => k.read q n (h.read q n g),
    fun q n => (k.write q n).trans (h.write q n)⟩

theorem retained_op (o : Op) (s : CPU) : Retained s.mem (o.step s).mem :=
  ⟨o.permissions s,fun q n => (o.memory_grants s q n).2,fun q n => (o.memory_grants s q n).1⟩

theorem retained_scalar (h : Replay bytes base s ops events t) : Retained s.mem t.mem := by
  induction h with
  | nil => exact ⟨fun _ => rfl,fun _ _ => id,fun _ _ => rfl⟩
  | @step s t o _ _ _ _ _ ih => exact (retained_op o s).trans ih

theorem retained_hash {code : List Instruction} (h : ImageExecution base s code t) :
    Retained s.mem t.mem := by
  induction h with
  | nil => exact ⟨fun _ => rfl,fun _ _ => id,fun _ _ => rfl⟩
  | @cons s t i _ _ _ _ ih => exact (retained_op (lift (.scalar i)) s).trans ih

theorem Path.retained (h : Path c s events t) : Retained s.mem t.mem := by
  induction h with
  | scalar _ run _ _ => exact retained_scalar run
  | hash run _ _ => exact retained_hash run.path
  | append _ _ l r => exact l.trans r

theorem single {f : Addr → Prop} {p : Addr} (hit : f p) :
    ∀ i < 1, f (p+BitVec.ofNat 64 i) := by
  intro i hi
  rw [show i = 0 by omega,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero]
  exact hit

theorem rights_real (h : Rights c.sc (c.cpu s).mem) : Rights c.sc s.mem :=
  ⟨fun p hit => (restricted_read (single hit)).symm.trans (h.read p hit),
   fun p hit => (restricted_write (single hit)).symm.trans (h.write p hit)⟩

theorem rights_view (h : Rights c.sc s.mem) : Rights c.sc (c.cpu s).mem :=
  ⟨fun p hit => (restricted_read (single hit)).trans (h.read p hit),
   fun p hit => (restricted_write (single hit)).trans (h.write p hit)⟩

theorem Retained.keep {m t : Memory} (h : Retained m t) (r : Rights sc m) : Rights sc t :=
  ⟨fun q g => h.read _ _ (r.read q g),fun q g => (h.write _ _).trans (r.write q g)⟩

structure ReadyCode (c : Context) (s : CPU) : Prop where
  worker : Placed c .worker s
  hash : ShaCode c.sha s.mem
  safe : ∀ q, (callerImage c.sha).Contains q → ¬c.sc.exclusive q
  execute : s.mem.canExec c.sha (Crypto.RISCV64.codeEnd + 2) = true

theorem ReadyCode.keep (h : ReadyCode c s) (path : Path c s events t) : ReadyCode c t := by
  have k := path.retained
  refine ⟨h.worker.keep path,h.hash.preserved (fun q g => path.frame q (h.safe q g))
    k.perm k.read,h.safe,?_⟩
  unfold Arm64.Memory.canExec
  rw [allPerm_eq_of_perm k.perm]
  exact h.execute

theorem ReadyCode.worker_view (h : ReadyCode c s) : c.Ready (c.cpu s) := h.worker.ready

theorem ReadyCode.realize (h : ReadyCode c s) (run : c.Local (c.cpu s) events t) :
    ∃ out, Path c s events out ∧ t = c.cpu out :=
  h.worker.realize run

#print axioms Retained.trans
#print axioms retained_op
#print axioms retained_scalar
#print axioms retained_hash
#print axioms Path.retained
#print axioms single
#print axioms rights_real
#print axioms rights_view
#print axioms Retained.keep
#print axioms ReadyCode.keep
#print axioms ReadyCode.worker_view
#print axioms ReadyCode.realize

end Crypto.BlsXmd.RISCV64
