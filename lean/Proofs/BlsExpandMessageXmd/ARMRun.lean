import Proofs.BlsExpandMessageXmd.ARMPost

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

def returnLog (c : Context) (s : State) :=
  frameReturnEvents (target c) (s.sp-96#64) 96 (s.readReg64 .lr)

inductive Trace (r : Request c s) : List InstructionObservation → Prop where
  | failure (no : route s ≠ .expand) : Trace r (failLog s)
  | success (ok : route s = .expand) {body : List InstructionObservation}
      (trace : WorkerTrace (r.plan ok) (r.input ok r.message) (r.input ok r.tag)
        (workerEntry c s) body) :
      Trace r ((callLog s ++ body) ++ returnLog c s)

noncomputable def Request.bound (r : Request c s) :=
  if ok : route s = .expand then 32+(r.plan ok).workerCost else 32

theorem Trace.bound {r : Request c s} (tr : Trace r log) : log.length ≤ r.bound := by
  have n := gate_length (start s) (route s)
  have h : (events s).length ≤ 24 := by
    rw [events,List.length_append]
    change 7+_ ≤ 24
    omega
  cases tr with
  | failure no =>
    rw [Request.bound,dif_neg no,failLog,List.length_append]
    change (events s).length+8 ≤ _
    omega
  | @success ok body worker =>
    rw [Request.bound,dif_pos ok,List.length_append,List.length_append,callLog,List.length_append]
    change (events s).length+1+body.length+7 ≤ _
    have := worker.bound
    omega

structure Loaded (c : Context) (s : State) : Prop where
  ready : ReadyCode c s
  safe : Code c.sc (c.code .wrapper)
  loaded : (c.code .wrapper).CodeLoaded s.mem

theorem Loaded.outer_view (h : Loaded c s) : (c.code .wrapper).CodeLoaded (c.cpu s).mem :=
  code_view h.loaded h.safe.held

theorem Loaded.keep (h : Loaded c s) (path : c.Path s log t) : Loaded c t :=
  ⟨h.ready.keep path,h.safe,h.safe.keep path h.loaded⟩

theorem Request.run (r : Request c (c.cpu s)) (front : Front (wrapper c) (c.cpu s))
    (loaded : Loaded c s) :
    ∃ out trace, c.Path s trace out ∧ Post r (c.cpu out) ∧ Trace r trace := by
  by_cases ok : route (c.cpu s) = .expand
  · obtain ⟨first,head,eq⟩ := c.lift (front.call ok)
    have entry := r.worker front ok
    rw [eq] at entry
    obtain ⟨last,body,middle,post,trace⟩ := entry.worker (loaded.ready.keep head)
    rw [← eq] at post trace
    have path := head.append middle
    have ret := finish (c := c) (r.recovered ok front post) post.returned
      (loaded.keep path).outer_view post.live
    obtain ⟨out,tail,eq'⟩ := c.lift ret
    refine ⟨out,_,path.append tail,?_,.success ok trace⟩
    rw [← eq'];exact r.accept ok front post
  · obtain ⟨out,ran,eq⟩ := c.lift (front.reject ok)
    refine ⟨out,_,ran,?_,.failure ok⟩
    rw [← eq];exact r.reject ok front

#print axioms Trace.bound
#print axioms Loaded.outer_view
#print axioms Loaded.keep
#print axioms Request.run

end Crypto.BlsExpandMessageXmd.ARM64
