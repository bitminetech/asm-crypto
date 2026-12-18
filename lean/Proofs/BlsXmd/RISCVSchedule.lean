import Proofs.BlsXmd.RISCVPath
import Proofs.Poly1305.RISCV64AeadSailSchedule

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

open Crypto.Poly1305.RISCV64 (decodeChunk ScheduledExecution)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.RISCV64 (TimingProfile)

/-- Place a scheduled instruction stream using the agreed bytes and
permissions of its linked image, including the final compressed fetch padding. -/
theorem schedule_segment {b : Addr} {bytes : List (Array UInt8)} {s t out : CPU}
    {code : List Op} {events : List (List Access)} (serial : Replay bytes b s code events out)
    (scope : BorrowScope) (granted : Allowed scope events)
    (env : MemorySchedule scope.protected) (tick : Nat)
    (agree : BorrowAgreement scope.protected s t)
    (image : loaded bytes b s) (place : ChunkCodePlacement bytes b s.mem)
    (held : ∀ i < byteLength bytes + 2, scope.protected (b + BitVec.ofNat 64 i))
    (ram : ∀ p, scope.protected p → RAMWindow p 1)
    (valid : (bytes.all fun bs => (decodeChunk bs).any validPoly) = true)
    (certificate : ∀ (m : Machine) n, DecodeProfile m → n < bytes.length →
      ChunkImageDecodeAt polyInstruction decodeChunk bytes m n)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m t) :
    ∃ final actual, OpSchedule polyInstruction Op.width Op.step Op.accesses env tick m t events final actual ∧
      StateAgrees final actual ∧ SystemRegistersAgree m final ∧ BorrowAgreement scope.protected out actual := by
  have inCode (i : Nat) (inside : i < byteLength bytes) := held i (by omega)
  obtain ⟨actual, path, preserved⟩ := serial.scheduled env tick agree
    (fun e he a ha => within_scope (granted e he a ha)) inCode
  have exec := canExec_cells_eq s.mem t.mem b (byteLength bytes + 2)
    (fun i hi => agree.memory _ (held i hi))
  have actualCode : loaded bytes b t := by
    intro i hi
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (agree.memory _ (inCode i hi)).symm)).trans (image i hi)
  have actualPlace : ChunkCodePlacement bytes b t.mem := ⟨place.window, exec ▸ place.executable, place.packed⟩
  have keepExec (n : Nat) (u : CPU) (rights : u.mem.canExec b (byteLength bytes + 2) = true) :
      (env.advance n u).canExec b (byteLength bytes + 2) = true := by
    rw [← canExec_cells_eq u.mem _ b _ (fun i hi => env.preserves n u _ (held i hi))]
    exact rights
  have placed := path.placement actualCode actualPlace inCode keepExec
    (fun e he a ha data => data_window_of_scope (granted e he a ha) ram data)
  obtain ⟨final, ran, actualView, stable⟩ := path.to_sail placed valid certificate board view
  exact ⟨final, actual, ran, actualView, stable, preserved⟩


theorem Part.valid (image : Image) (i : Part) :
    ((i.chunks image).all fun bs => (decodeChunk bs).any validPoly) = true := by
  cases i
  · exact wrapper_valid image
  · exact outer_valid

theorem Part.certificate (image : Image) (i : Part) (m : Machine) (n : Nat)
    (profile : DecodeProfile m) (inside : n < (i.chunks image).length) :
    ChunkImageDecodeAt polyInstruction decodeChunk (i.chunks image) m n := by
  cases i
  · exact sail_certificate image m n profile inside
  · exact outer_certificate m n profile inside

def unitTiming : TimingProfile := ⟨fun _ _ => 1,fun _ _ _ => 1,fun _ _ => rfl⟩

inductive Schedule {P : Addr → Prop} (env : MemorySchedule P) :
    Nat → Machine → CPU → Events → Machine → CPU → Prop where
  | scalar {tick m s log final out}
      (ran : OpSchedule polyInstruction Op.width Op.step Op.accesses env tick m s log final out) :
      Schedule env tick m s log final out
  | sha {tick m s log final out base serial a result}
      (segment : HashRun base serial a log result) (same : BorrowAgreement P serial s)
      (ran : runScheduled env unitTiming tick m s log.length =
        some (final,out,log.flatten,unitTiming.runCost (callCode a.size) serial)) :
      Schedule env tick m s log final out
  | append {tick m s mid t head tail final out}
      (left : Schedule env tick m s head mid t)
      (right : Schedule env (tick+head.length) mid t tail final out) :
      Schedule env tick m s (head ++ tail) final out

theorem Path.scheduled {c : Context} (path : Path c s events u) (env : MemorySchedule c.sc.protected)
    (tick : Nat) (start : CPU) (agree : BorrowAgreement c.sc.protected s start)
    {m : Machine} (board : ScalarBoard m) (state : StateAgrees m start) :
    ∃ final out, Schedule env tick m start events final out ∧ StateAgrees final out ∧
      SystemRegistersAgree m final ∧ BorrowAgreement c.sc.protected u out ∧ Allowed c.sc events := by
  induction path generalizing m tick start with
  | @scalar s out events part ops place run allow frame =>
    obtain ⟨f,v,ran,actual,sys,eq⟩ := schedule_segment run c.sc allow env tick agree
      place.image place.place place.held c.ram (part.valid c.image) (part.certificate c.image) board state
    exact ⟨f,v,.scalar ran,actual,sys,eq,allow⟩
  | hash run scope place =>
    obtain ⟨f,v,ran,actual,eq,sys⟩ := run.scheduled scope place env unitTiming tick start agree board state
    exact ⟨f,v,.sha run agree ran,actual,sys,eq,run.allowed scope⟩
  | @append s t u head tail _ _ left right =>
    obtain ⟨a,x,first,st,sys,eq,access⟩ := left tick start agree board state
    obtain ⟨b,y,last,st',sys',eq',access'⟩ := right (tick+head.length) x eq (board.of_system sys) st
    refine ⟨b,y,.append first last,st',sys.trans sys',eq',?_⟩
    intro e h
    exact (List.mem_append.mp h).elim (access e) (access' e)

#print axioms schedule_segment
#print axioms Part.valid
#print axioms Part.certificate
#print axioms Path.scheduled

end Crypto.BlsXmd.RISCV64
