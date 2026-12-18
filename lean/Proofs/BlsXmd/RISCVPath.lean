import Proofs.BlsXmd.RISCVHashSchedule
import Proofs.KzgChallenge.RISCVView
import Proofs.BlsXmd.ARMRange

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

inductive Part where
  | worker | wrapper
  deriving DecidableEq

def Part.chunks (image : Image) : Part → List (Array UInt8)
  | .worker => image.chunks
  | .wrapper => outerInstructions

def Part.address (base : Addr) : Part → Addr
  | .worker => base
  | .wrapper => base+3904

private instance packed_decidable (chunk : Array UInt8) : Decidable (ChunkPacked chunk) :=
  inferInstanceAs (Decidable (_ = _))

theorem Part.packed (image : Image) (i : Part) :
    ∀ chunk ∈ i.chunks image, ChunkPacked chunk := by
  cases i <;> cases image <;> decide +kernel

structure Context where
  image : Image
  base : Addr
  sc : BorrowScope
  ram : ∀ p, sc.protected p → RAMWindow p 1

def Context.sha (c : Context) := c.base + BitVec.ofInt 64 c.image.artifact.shaDelta
noncomputable abbrev Context.cpu (c : Context) := view c.sc
abbrev Context.Local (c : Context) := Crypto.BlsXmd.RISCV64.Local c.image.chunks c.base
abbrev Context.Ready (c : Context) := Crypto.BlsXmd.RISCV64.Ready c.image.chunks c.base

structure Placed (c : Context) (part : Part) (s : CPU) : Prop where
  image : loaded (part.chunks c.image) (part.address c.base) s
  align : (part.address c.base).toNat % 2 = 0
  place : ChunkCodePlacement (part.chunks c.image) (part.address c.base) s.mem
  held : ∀ i < byteLength (part.chunks c.image)+2, c.sc.protected (addr (part.address c.base) i)
  safe : ∀ i < byteLength (part.chunks c.image)+2, ¬c.sc.exclusive (addr (part.address c.base) i)

inductive Path (c : Context) : CPU → Events → CPU → Prop where
  | scalar {s out events part ops} (entry : Placed c part s)
      (run : Replay (part.chunks c.image) (part.address c.base) s ops events out)
      (allowed : Allowed c.sc events)
      (frame : ∀ p, ¬c.sc.exclusive p → out.mem.cells p = s.mem.cells p) :
      Path c s events out
  | hash {s out events a} (run : HashRun c.sha s a events out)
      (scope : HashScope c.sc c.sha s a) (place : CallerPlacement c.sha s (packet a).size) :
      Path c s events out
  | append {s t u head tail} (first : Path c s head t) (last : Path c t tail u) :
      Path c s (head ++ tail) u

variable {c : Context} {part : Part}

theorem Path.frame (path : Path c s events t) (p : Addr) (away : ¬c.sc.exclusive p) :
    t.mem.cells p = s.mem.cells p := by
  induction path with
  | scalar _ _ _ frame => exact frame p away
  | hash run scope _ =>
    exact run.frame p (fun hit => away (scope.owns p (.inl hit)))
      (fun hit => away (scope.owns p (.inr hit)))
  | append _ _ l r => exact r.trans l

theorem Placed.keep (h : Placed c part s) (path : Path c s events t) : Placed c part t := by
  refine ⟨?_,h.align,⟨h.place.window,?_,h.place.packed⟩,h.held,h.safe⟩
  · intro i hi
    have eq := path.frame _ (h.safe i (by omega))
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ eq)).trans (h.image i hi)
  · rw [canExec_cells_eq t.mem s.mem _ _ (fun i hi => path.frame _ (h.safe i hi))]
    exact h.place.executable

theorem Placed.ready (h : Placed c part s) :
    Ready (part.chunks c.image) (part.address c.base) (c.cpu s) := by
  refine ⟨?_,h.align,?_⟩
  · intro i hi
    simpa only [Context.cpu,view_mem,restricted_read8] using h.image i hi
  · rw [Context.cpu,view_mem,restricted_exec (fun i hi => h.held i (by omega))]
    exact (allPerm_true_iff _ _ _ _).mpr (fun i hi =>
      (allPerm_true_iff _ _ _ _).mp h.place.executable i (by omega))

theorem Placed.realize (h : Placed c part s)
    (run : Local (part.chunks c.image) (part.address c.base) (c.cpu s) events t) :
    ∃ out, Path c s events out ∧ t = c.cpu out := by
  obtain ⟨ops,replay⟩ := run
  have access := replay.borrowed_accesses (restricted_scope c.sc s.mem)
  obtain ⟨out,actual,eq,frame⟩ := restore_replay (scope := c.sc) replay s rfl
  exact ⟨out,.scalar h actual access frame,eq⟩

#print axioms Part.packed
#print axioms Path.frame
#print axioms Placed.keep
#print axioms Placed.ready
#print axioms Placed.realize

end Crypto.BlsXmd.RISCV64
