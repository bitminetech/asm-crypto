import Proofs.BlsXmd.ARMWorker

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

variable {d : Context} {q : Plan d} {dst' : Input q q.dst}
  {msg' : Input q q.msg} {trace : List InstructionObservation}

theorem Enter.boundArgs (r : Enter p msg dst s) (loaded : (c.code .worker).CodeLoaded s.mem) :
    BoundArgs p msg dst (argState (start s)) := by
  have init := local_path c (r.stack_ok.enter (entry_exact c.image).1 r.pc loaded r.live)
    (checkStraightLine_permitted (entry_exact c.image).1)
  exact (r.saved.bind (init.keeps_code loaded)).2.2

structure WorkerPublic (lhsmsg : Input p p.msg) (lhsdst : Input p p.dst) (s : CPU)
    (msg' : Input q q.msg) (dst' : Input q q.dst) (t : CPU) : Prop extends SamePublic p q where
  msgReg : lhsmsg.region = msg'.region
  msgOff : lhsmsg.offset = msg'.offset
  dstReg : lhsdst.region = dst'.region
  dstOff : lhsdst.offset = dst'.offset
  link : s.readReg64 .lr = t.readReg64 .lr
  length : s.readReg64 .x2 = t.readReg64 .x2

theorem WorkerPublic.enter (same : WorkerPublic msg dst s msg' dst' t)
    (l : Enter p msg dst s) (r : Enter q msg' dst' t)
    (a : (c.code .worker).CodeLoaded s.mem) (b : (d.code .worker).CodeLoaded t.mem) :
    enterEvents s = enterEvents t := by
  have sp : s.sp = t.sp := by
    rw [← BitVec.sub_add_cancel s.sp 96#64,← BitVec.sub_add_cancel t.sp 96#64,
      l.stack,r.stack,same.sp]
  have len : (start s).readReg64 .x2 = (start t).readReg64 .x2 := same.length
  have x := l.boundArgs a
  have y := r.boundArgs b
  simp only [enterEvents,l.pc,r.pc,sp,argEvents,l.saved.pc,r.saved.pc,l.saved.sp,r.saved.sp,
    l.saved.outReg,r.saved.outReg,len,tagTestEvents,x.pc,y.pc,x.sp,y.sp,x.dstReg,y.dstReg,
    x.branch,y.branch,Plan.tagPC,same.base,same.sp,same.uniform,same.dstReg,same.dst]

theorem WorkerTrace.public (same : WorkerPublic msg dst s msg' dst' t)
    (l : Enter p msg dst s) (r : Enter q msg' dst' t)
    (a : (c.code .worker).CodeLoaded s.mem) (b : (d.code .worker).CodeLoaded t.mem)
    (left : WorkerTrace p msg dst s events) (right : WorkerTrace q msg' dst' t trace) :
    events = trace ∧ p.workerCost = q.workerCost := by
  obtain ⟨_,body,rfl⟩ := left
  obtain ⟨_,rest,rfl⟩ := right
  obtain ⟨eq,cost⟩ := BodyTrace.public same.toSamePublic same.msgReg same.msgOff same.dstReg
    same.dstOff body rest
  simp only [same.enter l r a b,eq,exitEvents,same.link,same.base,same.sp,Plan.workerCost,cost,
    and_self]

#print axioms Enter.boundArgs
#print axioms WorkerPublic.enter
#print axioms WorkerTrace.public

end Crypto.BlsXmd.ARM64
