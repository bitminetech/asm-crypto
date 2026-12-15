import Proofs.KzgBatchInverse.RISCVFinish

namespace Crypto.Kzg.BatchInverse.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open Crypto.X25519.Invert.RISCV64 (Op observations execute scalar)
open Crypto.BlsG1Mul.Standard.RISCV64 (linkedCall)
open Crypto.RISCV64.Linked (checkFragment fragment_replay)



open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.FrInverse (encodeValue)


variable {c d : Context} {s t : CPU}
open Crypto.HMACSHA256.RISCV64 (frameSlot)

structure Resources (c : Context) : Prop where
  ready : Ready c c.entry
  live : Live c.entry
  canonical : c.req.Canonical (view c.entry)
  link : Link c

structure Result (s t : CPU) : Prop where
  output : (request s).outputs (view t) = reference ((request s).inputs (view s))
  status : t.reg 10#5 = 0#64
  pc : t.pc = s.reg 1#5
  stack : t.reg 2#5 = s.reg 2#5
  saved : ∀ i : Fin 13, t.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register

theorem Answer.result (a : Answer c s) (k : Link c) : Result c.entry (exitState s) := by
  have h := a.returned k
  refine ⟨?_,h.status.trans (zero_status _),h.returns,h.stack,h.saved⟩
  unfold view
  rw [h.memory,zero_effect]
  exact a.output

def instructionBound (r : Request) := bodyBound r.count + 16

theorem local_pair (same : Public c d) (left : Resources c) (right : Resources d)
    (data : c.req.inputs (view c.entry) = d.req.inputs (view d.entry)) :
    ∃ u w, ∃ es : List (List Access), c.Path c.entry es u ∧ d.Path d.entry es w ∧
      es.length ≤ instructionBound c.req ∧ Result c.entry u ∧ Result d.entry w := by
  have a : Inputs c (c.req.values (view c.entry)) := ⟨left.ready,left.live,left.canonical,rfl⟩
  have b : Inputs d (c.req.values (view c.entry)) := ⟨right.ready,right.live,right.canonical,
    congrArg (List.map Crypto.Kzg.FrInverse.decodeValue) data.symm⟩
  obtain ⟨s,t,es,p,q,len,h,g⟩ := body_pair same a b
  obtain ⟨eq,n⟩ := exit_public same h g
  have l := h.leave
  have r := g.leave
  rw [← eq] at r
  rw [Request.values_length] at len
  exact ⟨_,_,_,p.append l,q.append r,by rw [List.length_append];exact Nat.add_le_add len n,
    h.result left.link,g.result right.link⟩

#print axioms local_pair

end Crypto.Kzg.BatchInverse.RISCV64
