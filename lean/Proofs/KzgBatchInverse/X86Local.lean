import Proofs.KzgBatchInverse.X86Finish

namespace Crypto.Kzg.BatchInverse.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace callAt)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.X86_64 (DataByte)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.Keccak256 (byteLength)



open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.FrInverse (encodeValue)


variable {c d : Context} {s t : Cpu}
open Crypto.X86_64 (savedReg)
open Crypto.Kzg.FrPow.X86_64 (abiPlatform)

structure Resources (c : Context) : Prop where
  ready : Ready c c.entry
  live : Live c.entry
  canonical : c.req.Canonical (view c.entry)
  link : Link c

structure Result (s t : Cpu) : Prop where
  output : (request s).outputs (view t) = reference ((request s).inputs (view s))
  status : t.regs.get .rax = 0#64
  pc : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : t.regs.get .rsp = s.regs.get .rsp+8#64
  live : t.ms = none
  saved : ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i)
  platform : abiPlatform t = abiPlatform s

theorem Answer.result (a : Answer c s) (k : Link c) {es}
    (path : c.Path c.entry es s) : Result c.entry (exitState s) := by
  have h := a.returned k path
  have z := zero_effect _ a.regs.live
  refine ⟨?_,h.status.trans z.1,h.pc,h.stack,h.live,h.saved,(path.append (a.leave k path)).keeps_platform⟩
  unfold view
  rw [h.memory,z.2.2.1]
  exact a.output

def instructionBound (r : Request) := bodyBound r.count + 16

theorem local_pair (same : Public c d) (left : Resources c) (right : Resources d)
    (data : c.req.inputs (view c.entry) = d.req.inputs (view d.entry)) :
    ∃ u w, ∃ es : List Event, c.Path c.entry es u ∧ d.Path d.entry es w ∧
      es.length ≤ instructionBound c.req ∧ Result c.entry u ∧ Result d.entry w := by
  have a : Inputs c (c.req.values (view c.entry)) := ⟨left.ready,left.live,left.canonical,rfl⟩
  have b : Inputs d (c.req.values (view c.entry)) := ⟨right.ready,right.live,right.canonical,
    congrArg (List.map Crypto.Kzg.FrInverse.decodeValue) data.symm⟩
  obtain ⟨s,t,es,p,q,len,h,g⟩ := body_pair same a b
  obtain ⟨eq,n⟩ := exit_public same h g
  have l := h.leave left.link p
  have r := g.leave right.link q
  rw [← eq] at r
  rw [Request.values_length] at len
  exact ⟨_,_,_,p.append l,q.append r,by rw [List.length_append];exact Nat.add_le_add len n,
    h.result left.link p,g.result right.link q⟩

#print axioms local_pair

end Crypto.Kzg.BatchInverse.X86_64
