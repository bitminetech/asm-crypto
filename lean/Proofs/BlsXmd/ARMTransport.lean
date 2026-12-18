import Proofs.BlsXmd.ARMWorkerTrace
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 790000
namespace Crypto.BlsXmd.ARM64

open Arm64 (Reg Instr Memory)
open Crypto.ARM64.Imported

open Arm64 hiding State
local notation "CPU" => Arm64.State
open Crypto.HMACSHA256.ARM64 (programAt decodedEvents writeWords writeWords_canRead writeWords_canWrite
  writeWords_outside writeWords_byte read64_byte read64_eq_of_cells)

open Crypto.Baseline
open Crypto.BlsFp12Mul.ARM64 (view view_reg view_sp view_live view_pc view_mem view_scoped code_view)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Poly1305.ARM64 (Replay localInstruction checkStraightLine_permitted)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint stackRegion)
open Crypto.Kzg.Challenge.ARM64 (linked_readable)
open EthLib.Cryptography.Hash.Sha256 renaming hash → sha

open Crypto.ARM64.SHA (PreservedVectors)
open EthLib.Cryptography.Bls.HashToCurve (i2osp)

variable {c : Context} {p : Plan c} {s t u : CPU} {i j n : Nat}
  {site : HashSite} {events : List InstructionObservation} {a : ByteArray}

open Crypto.Reference (ByteList)
open Crypto.HMACSHA256 (EncodedByteList)

open EthLib.Cryptography.Bls.HashToCurve (oversizeDstPrefix)

variable {msg : Input p p.msg} {dst : Input p p.dst}

open Crypto.HMACSHA256.ARM64 (writeWords_word frameEnterEvents frameReturnEvents enteredState
  savedRegister restoreState saveCode restoreCode)

open Crypto.BlsFp6Mul.RISCV64 (restricted_read8 restricted_read64)
open Crypto.Kzg.FrPow.ARM64 (HardwareFPCRFrames modelStep modelEnvironment)
open Crypto.HMACSHA256 (BorrowedNative)
local notation "Machine" => Crypto.ARM64.CallFrame.State

theorem ProfileABI.transport {fast : Bool} (h : ProfileABI fast s t)
    (cpu : CPUProjection t = CPUProjection u) : ProfileABI fast s u := by
  have reg (r : Reg) : u.readReg64 r = t.readReg64 r := by
    simpa only [projection_read64] using (congrArg (fun st => st.readReg64 r) cpu).symm
  exact ⟨funext fun i => (reg _).trans (congrFun h.nonvolatile i),
    (congrArg Arm64.State.sp cpu).symm.trans h.stack,
    (vector_registers (show u.vregs = t.vregs from (congrArg Arm64.State.vregs cpu).symm)).trans h.vectors,
    fun slow => (congrArg Arm64.State.vregs cpu).symm.trans (h.scalar slow),
    (congrArg Arm64.State.fpsr cpu).symm.trans h.fpsr,
    (congrArg Arm64.State.tpidrEl0 cpu).symm.trans h.threadPointer⟩

theorem encoded_real {r : Address} {v : ByteList}
    (enc : EncodedByteList (c.cpu s).mem r v) : EncodedByteList s.mem r v :=
  ⟨(restricted_read64 _ _ _).symm.trans enc.size,
   (restricted_read64 _ _ _).symm.trans enc.offset,
   (restricted_read64 _ _ _).symm.trans enc.count,
   fun j => (restricted_read8 _ _ _).symm.trans (enc.bytes j)⟩

structure Return (c : Context) (s t : CPU) (code : Address) : Prop where
  status : t.readReg64 .x0 = code
  returned : t.pc = s.readReg64 .lr
  live : t.status = .Running
  abi : ProfileABI c.image.fast s t
  frame : ∀ q, c.sc.protected q → ¬c.sc.exclusive q → t.mem.cells q = s.mem.cells q

theorem Path.result {code : Address} (run : c.Path s events t)
    (reg : CPUProjection t = CPUProjection u) (mem : SameCellsOn c.sc.protected t.mem u.mem)
    (status : t.readReg64 .x0 = code) (pc : t.pc = s.readReg64 .lr) (live : t.status = .Running)
    (abi : ProfileABI c.image.fast s t) : Return c s u code := by
  have zero : u.readReg64 .x0 = t.readReg64 .x0 := by
    simpa only [projection_read64] using (congrArg (fun st => st.readReg64 .x0) reg).symm
  exact ⟨zero.trans status,(congrArg Arm64.State.pc reg).symm.trans pc,
    (congrArg Arm64.State.status reg).symm.trans live,abi.transport reg,
    fun q held away => (mem q held).symm.trans (run.frame q away)⟩

structure WorkerResult (p : Plan c) (s t : CPU) : Prop extends Return c s t 0 where
  value : ∃ v : ByteList, v.WellFormed ∧ v.size = p.uniform.bytes ∧ v.offset = 24 ∧
    reference p.msg p.dst p.n = .ok v.bytes ∧ EncodedByteList t.mem p.uniform.base v

theorem WorkerPost.result (r : WorkerPost p (c.cpu s) (c.cpu t))
    (run : c.Path s events t) (reg : CPUProjection t = CPUProjection u)
    (mem : SameCellsOn c.sc.protected t.mem u.mem) : WorkerResult p s u := by
  have enc := encoded_real (c := c) (s := t) r.output
  have output := enc.preserved (output_valid p.capacity) (Nat.le_refl p.uniform.bytes)
    p.valid (after := u.mem) (fun q held => (mem q (.inr (p.outputHeld q held))).symm)
  exact ⟨run.result reg mem r.success r.returned r.live
    ⟨r.abi.nonvolatile,r.abi.stack,r.abi.vectors,r.abi.scalar,r.abi.fpsr,r.abi.threadPointer⟩,
    _,output_valid p.capacity,rfl,rfl,ethlib _ _ _ p.length,output⟩

#print axioms ProfileABI.transport
#print axioms encoded_real
#print axioms Path.result
#print axioms WorkerPost.result

end Crypto.BlsXmd.ARM64
