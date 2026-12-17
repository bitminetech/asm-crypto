import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86IndexSchedule
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

open Crypto.Baseline (Address Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.X86_64 (DataByte)
open Crypto.BlsG1Mul.Standard.X86_64 (callAt call_effect)
open Crypto.ARM64.Imported (caller_region_contains_offset)

namespace CallSite
variable {s v u : Cpu} {b : Buffers} {q : Request} {base : Address}
  {fixed : Region → Prop} {c : CallSite}

def events (c : CallSite) (base sp : Address) : Trace :=
  [(base + BitVec.ofNat 64 c.offset,callAt c.offset c.delta,[⟨true,sp-8#64,8⟩])]

theorem scheduled (pos : AtCall base c v) (entry : EntryData s b q fixed)
    (frame : v.regs.get .rsp = s.regs.get .rsp - 72#64)
    (ctx : IndexMark.Context base b (stack s) fixed v) (tick : Nat)
    (live : v.ms = none) (target : canonical (c.target base) = true)
    : ∃ w u, Coupled (ownership b (stack s) fixed) v w ∧ Launch s w u c base ∧
      Allowed (ownership b (stack s) fixed) (c.events base (v.regs.get .rsp)) ∧
      LinkedSchedule (mainFamily base) ctx.auth ctx.env tick v (c.events base (v.regs.get .rsp)) u := by
  have l := pos.launch entry frame
  have slot (p : Address) (hit : DataByte ⟨true,v.regs.get .rsp-8#64,8⟩ p) :
      canonical p = true ∧ ctx.auth.writable p := by
    obtain ⟨j,lt,rfl⟩ := hit
    apply ctx.rights.write
    apply Or.inl
    apply l.frame.held
    have sp : (c.child base v).regs.get .rsp = v.regs.get .rsp - 8#64 :=
      Regs.get_set_same v.regs .rsp (v.regs.get .rsp - 8#64)
    rw [← sp]
    exact caller_region_contains_offset _ l.frame.link j lt
  have path := c.dispatch base v ctx.auth pos live target ctx.code ctx.text slot
  have observed : [(v.rip,callAt c.offset c.delta,[⟨true,v.regs.get .rsp-8#64,8⟩])] =
      c.events base (v.regs.get .rsp) := by unfold AtCall at pos;rw [pos];rfl
  obtain ⟨m,run,_,allowed⟩ := schedule ctx.env tick ctx.scope ctx.held path
  let w := {v with mem := ctx.env.memory tick v}
  have empty {a d : Cpu} {k : Nat}
      (p : LinkedSchedule (mainFamily base) ctx.auth ctx.env k a [] d) : d = a := by
    cases p
    rfl
  have eq : {c.child base v with mem := m} = c.child base w := by
    have result : {c.child base v with mem := m} = X86.step (callAt c.offset c.delta) w := by
      cases run with
      | step _ _ _ _ _ tail => exact empty tail
    exact result.trans (call_effect base c.offset c.delta w pos live target)
  rw [eq,observed] at run
  rw [observed] at allowed
  have here : AtCall base c w := pos
  exact ⟨w,_,Coupled.of_kept v _ (ctx.env.keeps tick v),here.launch entry frame,allowed,run⟩

#print axioms scheduled
end CallSite
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
