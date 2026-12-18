import Proofs.BlsXmd.X86Worker
import Proofs.BlsXmd.X86Schedule

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
namespace Crypto.BlsXmd.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event DataByte platformState)
open Crypto.X86_64.Linked (Family LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.HMACSHA256.X86_64 (localAccesses PermittedAccesses copyByte rangeEvents)
open Crypto.Keccak256 (byteLength)

open Crypto.X86_64 (NativeSerial SameContext byteView ReportedAccess ScheduledExecution)
open Crypto.X86_64.SHA (stablePlatform)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.HMACSHA256.X86_64 (authorized_event ScopedAuthority)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)


variable {c d : Context} {s t u v : Cpu} {ev trace : List Event} {a b : ByteArray}

variable {off : Nat} {ops : List Instr} {j : Bool}

open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice regionSlice_valid
  regionSlice_inside regionSlices_disjoint EncodedByteList)
open Crypto.BlsXmd.ARM64 (addr addr_add addr_aligned)
open Crypto.X86_64 (byteView_read byteView_read64)

variable {w : Region} {sp : Val} {site : HashSite}

open Crypto.BlsXmd.ARM64 (Holds Writes)
open Crypto.HMACSHA256.X86_64 (store64_outside)
open EthLib.Cryptography.Hash.Sha256 renaming hash → sha

open Crypto.Kzg.Challenge.X86_64 (move_q lea_q store_imm_q store_reg_q move_imm_d)
open Crypto.X86_64 (dataAccesses operandAccess byteView_write64 byteView_write)
open Crypto.BlsXmd.ARM64 (headerMem encoded_packet header_frame)

open Crypto.BlsXmd.ARM64 (Same part_mem part_byte)

open Crypto.BlsXmd.ARM64 (read_slice addr_ne)
open Crypto.HMACSHA256.X86_64 (copyEvents copySteps)

variable {p : Plan c} {q : Plan d} {i k n : Nat}

open Crypto.X86_64 (read64_write64)

open Crypto.HMACSHA256.ARM64 (writeWords writeWords_byte)
open Crypto.HMACSHA256.X86_64 (rangeEvents_append)

open Crypto.BlsXmd.ARM64 (transfer transfer_data zeroBlock withLength length_size triple_frame triple_data trunc_nat)

open Crypto.Reference (ByteList)

open Crypto.BlsXmd.ARM64 (append_byte)
open EthLib.Cryptography.Bls.HashToCurve (oversizeDstPrefix)
variable {msg : Input p p.msg} {dst : Input p p.dst}

open Crypto.HMACSHA256.ARM64 (writeWords_word)

open Crypto.Poly1305.X86_64 (callerEnter callerStack enteredCaller entered_caller_state
  caller_enter_execution caller_leave_execution)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset pushedMemory frame_saved_memory
  frame_saved_outside frame_saved_word saveSlots saveRegister returnCode popInstruction
  returnSlots restoreSlot pop_step release_step releaseFrame restoredState restored_stack_and_link
  restored_register restored_live restored_status)
open Crypto.X86_64 (savedReg)
variable {bytes : Val}

open Crypto.HMACSHA256 (BorrowedNative)
variable {base : Val}

structure Return (c : Context) (s t : Cpu) (code : Val) : Prop where
  status : t.regs.get .rax = code
  returned : Returned s t
  platform : stablePlatform t = stablePlatform s
  frame : ∀ q, c.sc.protected q → ¬c.sc.exclusive q → t.mem.read q = s.mem.read q

theorem Path.result {code : Val} {m : Mem} (run : Path c s ev t)
    (agree : KeepsBorrowed c.sc t.mem.read m.read) (status : t.regs.get .rax = code)
    (abi : Returned s t) : Return c s {t with mem := m} code :=
  ⟨status,⟨abi.live,abi.stack,abi.pc,abi.preserved⟩,run.platform,
    fun q held away => (agree q held).trans (run.frame q away)⟩

structure WorkerResult (p : Plan c) (s t : Cpu) : Prop extends Return c s t 0 where
  value : ∃ v : ByteList, v.WellFormed ∧ v.size = p.uniform.bytes ∧ v.offset = 24 ∧
    reference p.msg p.dst p.n = .ok v.bytes ∧ EncodedByteList (byteView t.mem) p.uniform.base v

theorem WorkerPost.result (r : WorkerPost p s t)
    (run : Path c s ev t) {m : Mem} (agree : KeepsBorrowed c.sc t.mem.read m.read) :
    WorkerResult p s {t with mem := m} := by
  have output := r.output.preserved (output_valid p.capacity) (Nat.le_refl p.uniform.bytes)
    p.valid (after := byteView m) (fun q held => view_cell (agree q (.inr (p.outputHeld q held))))
  exact ⟨run.result agree r.success r.abi,_,output_valid p.capacity,rfl,rfl,ethlib _ _ _ p.length,output⟩

def programRegion (c : Context) : Region := ⟨c.base,612⟩
def privateStack (s : Cpu) := stackRegion (s.regs.get .rsp) 584

structure Grants (msg : Input p p.msg) (dst : Input p p.dst) (s : Cpu) : Prop where
  shared : ∀ q, c.sc.shared q → msg.region.Contains q ∨ dst.region.Contains q ∨
    (lengthRegion s).Contains q ∨ (domainRegion c).Contains q ∨ (linkage s).Contains q ∨
    (programRegion c).Contains q ∨ c.hashRegion.Contains q
  exclusive : ∀ q, c.sc.exclusive q → p.work.Contains q ∨ p.uniform.Contains q ∨ (privateStack s).Contains q
  apart : ∀ q, c.sc.shared q → ¬c.sc.exclusive q
  ret : ∀ q, (linkage s).Contains q → c.sc.shared q

structure Call (base : Val) where
  context : Context
  entry : context.base = base
  plan : Plan context
  msg : Input plan plan.msg
  dst : Input plan plan.dst
  cpu : Cpu
  code : Loaded context cpu
  codeFits : (programRegion context).Valid
  stackFits : 584 ≤ (cpu.regs.get .rsp).toNat
  rights : Grants msg dst cpu
  ready : Enter plan msg dst cpu
  workHeader : ((byteView cpu.mem).read64 plan.work.base).toNat = plan.work.bytes
  outputHeader : ((byteView cpu.mem).read64 plan.uniform.base).toNat = plan.uniform.bytes
  msgSize : msg.size < 2^64
  dstSize : dst.size < 2^64

abbrev Call.Environment (a : Call base) := a.context.Environment

def Call.Run (a : Call base) (env : a.Environment) (events : List Event) (out : Cpu) : Prop :=
  Scheduled a.context env 0 a.cpu events out

def Call.Result (a : Call base) (out : Cpu) : Prop := WorkerResult a.plan a.cpu out

def Call.Public (a b : Call base) : Prop := WorkerPublic a.msg a.dst a.cpu b.msg b.dst b.cpu

theorem Call.execute (a : Call base) (env : a.Environment) :
    ∃ out log, a.Run env log out ∧ a.Result out ∧
      WorkerTrace a.plan a.msg a.dst a.cpu log ∧ Allowed a.context log := by
  obtain ⟨t,log,path,result,trace⟩ := a.ready.worker a.code
  obtain ⟨m,ran,eq,access⟩ := path.scheduled env 0 a.cpu.mem (.refl _ _)
  exact ⟨_,log,ran,result.result path eq,trace,access⟩

#print axioms Path.result
#print axioms WorkerPost.result
#print axioms Call.execute

end Crypto.BlsXmd.X86_64
