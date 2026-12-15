import Proofs.KzgBatchInverse.ARMFinish

namespace Crypto.Kzg.BatchInverse.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)



open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.FrInverse (encodeValue)


variable {c d : Context} {s t : State}
open Crypto.HMACSHA256.ARM64 (savedRegister)

structure Resources (c : Context) : Prop where
  ready : Ready c c.entry
  live : Live c.entry
  canonical : c.req.Canonical (view c.entry)
  link : Link c

structure Result (s t : State) : Prop where
  output : (request s).outputs (view t) = reference ((request s).inputs (view s))
  status : t.readReg64 .x0 = 0#64
  pc : t.pc = s.readReg64 .lr
  stack : t.sp = s.sp
  live : t.status = .Running
  saved : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)

theorem Answer.result (a : Answer c s) (k : Link c) : Result c.entry (exitState s) := by
  have h := a.returned k
  rw [exit_eq]
  refine ⟨?_,h.value.trans (zero_status _),h.pc,h.stack,h.live,h.saved⟩
  unfold view
  rw [h.memory,zero_effect]
  exact a.output

def instructionBound (r : Request) := bodyBound r.count + 16

theorem local_pair (same : Public c d) (left : Resources c) (right : Resources d)
    (lr : c.entry.readReg64 .lr = d.entry.readReg64 .lr)
    (data : c.req.inputs (view c.entry) = d.req.inputs (view d.entry)) :
    ∃ u w, ∃ es : List InstructionObservation, c.Path c.entry es u ∧ d.Path d.entry es w ∧
      es.length ≤ instructionBound c.req ∧ Result c.entry u ∧ Result d.entry w := by
  have a : Inputs c (c.req.values (view c.entry)) := ⟨left.ready,left.live,left.canonical,rfl⟩
  have b : Inputs d (c.req.values (view c.entry)) := ⟨right.ready,right.live,right.canonical,
    congrArg (List.map Crypto.Kzg.FrInverse.decodeValue) data.symm⟩
  obtain ⟨s,t,es,p,q,len,h,g⟩ := body_pair same a b
  obtain ⟨eq,n⟩ := exit_public same h g left.link right.link lr
  have l := h.leave left.link
  have r := g.leave right.link
  rw [← eq] at r
  rw [Request.values_length] at len
  exact ⟨_,_,_,p.append l,q.append r,by rw [List.length_append];exact Nat.add_le_add len n,
    h.result left.link,g.result right.link⟩

#print axioms local_pair

end Crypto.Kzg.BatchInverse.ARM64
