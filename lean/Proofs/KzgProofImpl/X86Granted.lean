import Proofs.KzgProofImpl.X86History
namespace Crypto.Kzg.ProofImpl.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 6800000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (DataGrants step_add_operand)
open Crypto.X86_64 (DataByte)
variable {c d : Context} {s t u v : Cpu} {k : Site} {i : Nat} {op : Field} {x y : Fr}


set_option linter.unusedSimpArgs false
open Crypto.ARM64.Imported (caller_region_write caller_region_contains_offset)
open Crypto.Kzg.BatchInverse.X86_64 (WriteWord)
open Crypto.X86_64 (Environment ReportedAccess byteView_read64)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Kzg.Domain.Qualified.X86_64 (shifted)
open Crypto.Kzg.Evaluate.X86_64 (same_cells)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
variable {es fs gs : List Event} {m n : Mem} {a : Edge}



open Crypto.Kzg.Domain.Qualified.X86_64 (Call StaticMap Invocation table frame incoming)
open Crypto.Kzg.FrPow.X86_64 (abiPlatform)
variable {j : Session c} {k' : Session d}

theorem Transit.eval_enter (a : Transit c .evaluate s u fs)
    (valid : c.req.eval.Canonical (view s)) (im : ImageFacts j) (r : Reached j es u m) :
    Evaluate.X86_64.Resources (evalCtx c {u with mem := m}) ∧ RegionMap j (evalCtx c {u with mem := m}).scope ∧
    (evalCtx c {u with mem := m}).point = (evalCtx c u).point ∧
    c.req.eval.answer (byteView m) = c.req.eval.answer (view u) := by
  have b := a.eval_resources valid (im.ret .evaluate)
    (im.eval u a.push.pc a.push.stack a.evaluate_request r.loaded).1
  obtain ⟨ins,shared⟩ := im.eval {u with mem := m} a.push.pc a.push.stack a.evaluate_request r.actual
  have eq : (evalCtx c u).req = c.req.eval := a.evaluate_request
  have data := b.inputs.valid
  rw [eq] at data
  have layout := a.push.active.ready.layout
  have h := r.held.data
  have pin := r.held.link layout a.push.stack
  have actual : (evalCtx c {u with mem := m}).req = c.req.eval := a.evaluate_request
  refine ⟨ins.resources b.live ?_ b.ready.layout b.ready.read b.ready.write
    ⟨?_,b.link.read,b.link.frozen⟩ b.rights,.of_shared shared (fun p hp => (b.ready.write p hp).2.1),?_,?_⟩
  · rw [actual]
    exact h.stable.shared.canonical layout.valid data
  · change canonical (m.readSize .q (u.regs.get .rsp)) = true
    rw [pin];exact b.link.canonicalPC
  · rw [Evaluate.X86_64.Context.point,Evaluate.X86_64.Context.point,actual,eq]
    exact (h.stable.shared.eval layout.valid).1
  · exact h.eval layout.valid

theorem Transit.hit_enter (a : Transit c .hit s u fs) (idx : AtIndex c s i (scanChoice true)) (hi : i < 4096)
    (valid : (c.req.hit i).Canonical (view s)) (im : ImageFacts j) (r : Reached j es u m) :
    QuotientInDomain.X86_64.Resources (hitCtx c {u with mem := m}) ∧ RegionMap j (hitCtx c {u with mem := m}).scope ∧
    (hitCtx c {u with mem := m}).point = (hitCtx c u).point ∧
    (c.req.hit i).answer (byteView m) = (c.req.hit i).answer (view u) := by
  have b := a.hit_resources idx trivial hi valid (im.ret .hit)
    (im.hit u i hi a.push.pc a.push.stack (a.hit_request idx trivial) r.loaded).1
  obtain ⟨ins,shared⟩ := im.hit {u with mem := m} i hi a.push.pc a.push.stack (a.hit_request idx trivial) r.actual
  have eq : (hitCtx c u).req = (c.req.hit i) := (a.hit_request idx trivial)
  have data := b.inputs.valid
  rw [eq] at data
  have layout := a.push.active.ready.layout
  have h := r.held.data
  have pin := r.held.link layout a.push.stack
  have actual : (hitCtx c {u with mem := m}).req = (c.req.hit i) := (a.hit_request idx trivial)
  refine ⟨ins.resources b.live ?_ b.ready.layout b.ready.read b.ready.write
    ⟨?_,b.link.read,b.link.frozen⟩ b.rights,.of_shared shared (fun p hp => (b.ready.write p hp).2.1),?_,?_⟩
  · rw [actual]
    exact (h.args layout hi data).1
  · change canonical (m.readSize .q (u.regs.get .rsp)) = true
    rw [pin];exact b.link.canonicalPC
  · rw [QuotientInDomain.X86_64.Context.point,QuotientInDomain.X86_64.Context.point,actual,eq]
    exact congrArg FrInverse.decodeValue (h.root layout hi)
  · exact (h.args layout hi data).2

end Crypto.Kzg.ProofImpl.X86_64
