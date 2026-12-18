import Proofs.BlsXmd.ARMTransport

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

def programRegion (prog : Program) : Region := ⟨prog.base,prog.code.length⟩

/-- Caller grants cover only these input buffers, loaded image and private writable regions. -/
structure Grants (msg : Input p p.msg) (dst : Input p p.dst) (s : CPU) : Prop where
  shared : ∀ q, c.sc.shared q → msg.region.Contains q ∨ dst.region.Contains q ∨
    (lengthRegion s).Contains q ∨ (domainRegion c).Contains q ∨
    (programRegion (c.code .worker)).Contains q ∨ (hashText c.image.fast c.sha).Contains q
  exclusive : ∀ q, c.sc.exclusive q → p.work.Contains q ∨ p.uniform.Contains q ∨
    p.save.Contains q ∨ (stackRegion p.sp 416).Contains q
  apart : ∀ q, c.sc.shared q → ¬c.sc.exclusive q

structure Call (base : Address) where
  context : Context
  entry : context.base = base
  plan : Plan context
  msg : Input plan plan.msg
  dst : Input plan plan.dst
  cpu : CPU
  fpcr : BitVec 32
  code : ReadyCode context cpu
  codeFits : (programRegion (context.code .worker)).Valid
  baseAligned : base.toNat % 4 = 0
  linkAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  stackFits : 512 ≤ cpu.sp.toNat
  rights : Grants msg dst cpu
  ready : Enter plan msg dst (context.cpu cpu)
  msgAligned : msg.region.base.toNat % 8 = 0
  dstAligned : dst.region.base.toNat % 8 = 0
  lengthAligned : (cpu.readReg64 .x2).toNat % 8 = 0
  outputAligned : plan.uniform.base.toNat % 8 = 0
  workHeader : (cpu.mem.read64 plan.work.base).toNat = plan.work.bytes
  outputHeader : (cpu.mem.read64 plan.uniform.base).toNat = plan.uniform.bytes
  msgSize : msg.size < 2^64
  dstSize : dst.size < 2^64

variable {base : Address}

abbrev Call.Environment (a : Call base) := BorrowEnvironment a.context.sc (fun _ => True)

def Call.Run (a : Call base) (env : a.Environment) (events : List InstructionObservation)
    (out : Machine) : Prop :=
  Schedule a.context.code env a.context.image.fast a.context.sha modelStep (modelEnvironment env)
    0 ⟨a.cpu,a.fpcr⟩ events out

def Call.Result (a : Call base) (out : Machine) : Prop :=
  out.fpcr = a.fpcr ∧ WorkerResult a.plan a.cpu out.cpu

def Call.Public (a b : Call base) : Prop :=
  WorkerPublic a.msg a.dst (a.context.cpu a.cpu) b.msg b.dst (b.context.cpu b.cpu)

theorem Call.execute (a : Call base) (env : a.Environment) :
    ∃ out log, a.Run env log out ∧ a.Result out ∧
      WorkerTrace a.plan a.msg a.dst (a.context.cpu a.cpu) log ∧
      ∀ e ∈ log, CallAccess a.context.sc (observedAccessEvent e) := by
  obtain ⟨t,log,path,result,trace⟩ := a.ready.worker a.code
  obtain ⟨out,ran,reg,mem,access⟩ := path.scheduled env a.fpcr 0 a.cpu rfl (fun _ _ => rfl)
  exact ⟨⟨out,a.fpcr⟩,log,ran,⟨rfl,result.result path reg mem⟩,trace,access⟩

#print axioms Call.execute

end Crypto.BlsXmd.ARM64
