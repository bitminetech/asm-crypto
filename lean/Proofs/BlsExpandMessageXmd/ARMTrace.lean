import Proofs.BlsExpandMessageXmd.ARMRun

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000
namespace Crypto.BlsExpandMessageXmd.ARM64

open Arm64 (Reg State Instr Memory)
open Crypto.ARM64.Imported

open Crypto.BlsXmd hiding State
open Crypto.BlsXmd.ARM64 (outer addr Address fragment)
open Crypto.HMACSHA256.ARM64 (programAt decodedEvents saveCode restoreCode)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine checkStraightLine_permitted localInstruction)

open Crypto.Baseline hiding Address
open Crypto.BlsXmd.ARM64 (Context Plan Part Input Stack Saved Plain ProfileABI ReadyCode Code
  Access Writes Same Holds Enter WorkerPost WorkerTrace WorkerPublic Return Schedule
  lengthRegion domainRegion programRegion vector_registers hashText Window)
open Crypto.HMACSHA256.ARM64 (frameEnterEvents frameReturnEvents restoreState savedRegister
  writeWords_canRead writeWords_word)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.BlsFp12Mul.ARM64 (code_view)
open Crypto.HMACSHA256 (stackRegion EncodedByteList BorrowedNative)
open Crypto.Reference (ByteList)
open EthLib.Cryptography.Bls.HashToCurve (oversizeDstPrefix)
open Crypto.Kzg.FrPow.ARM64 (modelStep modelEnvironment)
local notation "Machine" => Crypto.ARM64.CallFrame.State

variable {c : Context} {s t u : State} {log : List InstructionObservation}

variable {d : Context} {r : Request c s} {k : Request d t} {trace : List InstructionObservation}

structure SameRequest (r : Request c s) (k : Request d t) : Prop where
  image : c.image = d.image
  base : c.base = d.base
  headers : Public s t
  link : s.readReg64 .lr = t.readReg64 .lr
  msgRegion : r.message.region = k.message.region
  msgOffset : r.message.value.offset = k.message.value.offset
  dstRegion : r.tag.region = k.tag.region
  dstOffset : r.tag.value.offset = k.tag.value.offset

theorem SameRequest.worker (h : SameRequest r k) (ok : route s = .expand)
    (yes : route t = .expand) :
    WorkerPublic (r.input ok r.message) (r.input ok r.tag) (workerEntry c s)
      (k.input yes k.message) (k.input yes k.tag) (workerEntry d t) := by
  have eq := h.headers
  refine ⟨⟨h.image,h.base,?_,?_,?_,?_,?_,?_⟩,h.msgRegion,h.msgOffset,h.dstRegion,h.dstOffset,?_,?_⟩
  · change nested s = nested t
    rw [nested,nested,eq.sp]
  · change (⟨s.readReg64 .x3,r.scratch.extent⟩ : Region) = ⟨t.readReg64 .x3,k.scratch.extent⟩
    rw [← r.scratch.size,← k.scratch.size,show s.mem.read64 (s.readReg64 .x3) = _ from eq.workEq,eq.p3];rfl
  · change (⟨s.readReg64 .x4,r.uniform.extent⟩ : Region) = ⟨t.readReg64 .x4,k.uniform.extent⟩
    rw [← r.uniform.size,← k.uniform.size,show s.mem.read64 (s.readReg64 .x4) = _ from eq.outputEq,eq.p4];rfl
  · exact congrArg BitVec.toNat eq.lenEq
  · exact r.message.count.symm.trans ((congrArg BitVec.toNat eq.msgEq).trans k.message.count)
  · exact r.tag.count.symm.trans ((congrArg BitVec.toNat eq.dstEq).trans k.tag.count)
  · change target c = target d
    rw [target,target,wrapper,wrapper,h.base]
  · exact (call_stable c s).p2.trans (eq.p2.trans (call_stable d t).p2.symm)

theorem before_sp (s : State) : (before s).sp = s.sp-96#64 := (gate_stable _ _).sp

theorem Trace.public (same : SameRequest r k)
    (a : Front (wrapper c) s) (b : Front (wrapper d) t)
    (ca : (c.code .worker).CodeLoaded s.mem) (cb : (d.code .worker).CodeLoaded t.mem)
    (left : Trace r log) (right : Trace k trace) : log = trace := by
  have routeEq := same.headers.route_eq
  have base : wrapper c = wrapper d := by rw [wrapper,wrapper,same.base]
  have other : Front (wrapper c) t := by rw [base];exact b
  have head := a.public_events other same.headers
  have pc : (before s).pc = (before t).pc := by
    rw [before,before,a.gates.pc,b.gates.pc,routeEq,base]
  have sp := same.headers.sp
  cases left with
  | failure no =>
    cases right with
    | success yes _ => exact False.elim (no (routeEq.trans yes))
    | failure _ => rw [failLog,failLog,head,rejectEvents,rejectEvents,pc,before_sp,before_sp,sp,same.link]
  | @success ok xs l =>
    cases right with
    | failure no => exact False.elim (no (routeEq.symm.trans ok))
    | @success yes ys y =>
      have body := WorkerTrace.public (same.worker ok yes) (r.worker a ok) (k.worker b yes)
        ((a.call ok).keeps_code ca) ((b.call yes).keeps_code cb) l y
      have jumpEq : instructionObservation jump (before s) = instructionObservation jump (before t) := by
        change (⟨(before s).pc,(before s).pc+ -4416#64,(before s).sp,(before s).sp,[]⟩ :
          InstructionObservation) = ⟨(before t).pc,(before t).pc+ -4416#64,(before t).sp,(before t).sp,[]⟩
        rw [pc,before_sp,before_sp,sp]
      rw [callLog,callLog,head,jumpEq,body.1,returnLog,returnLog,sp,same.link,target,target,base]

#print axioms SameRequest.worker
#print axioms before_sp
#print axioms Trace.public

end Crypto.BlsExpandMessageXmd.ARM64
