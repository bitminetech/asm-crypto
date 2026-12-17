import Proofs.KzgProofImpl.X86Access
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

variable {es fs : List (Event)}

theorem Transit.eval_public (a : Transit c .evaluate s u es) (b : Transit d .evaluate t v fs) (same : Public c d) :
    Evaluate.X86_64.Public (evalCtx c u) (evalCtx d v) := by
  refine ⟨?_,?_,?_,same.adx⟩
  · change u.rip = v.rip
    rw [a.push.pc,b.push.pc,same.base,same.adx]
  · change Evaluate.X86_64.layoutAt u = Evaluate.X86_64.layoutAt v
    rw [Evaluate.X86_64.layoutAt,Evaluate.X86_64.layoutAt,a.push.stack,b.push.stack,same.stack]
  · change Evaluate.X86_64.request u = Evaluate.X86_64.request v
    rw [a.evaluate_request,b.evaluate_request,same.req]

theorem Transit.eval_point (a : Transit c .evaluate s u es) :
    (evalCtx c u).point = c.req.eval.atZ (view s) := by
  have l := a.start.active.ready.layout
  have only := reserved l a.memory
  have eq : (evalCtx c u).req = c.req.eval := a.evaluate_request
  rw [Evaluate.X86_64.Context.point,eq]
  exact ((only.space l).shared.eval l.valid).1

theorem eval_returns (p : Evaluate.X86_64.Result s t) : ChildReturn s t :=
  ⟨p.pc,p.stack,p.live,
    p.saved 0,
    p.saved 1,
    p.saved 2,
    p.saved 3,
    p.saved 4,
    p.saved 5⟩

theorem Transit.hit_public (a : Transit c .hit s u es) (b : Transit d .hit t v fs) (same : Public c d)
    (i₀ : AtIndex c s i (scanChoice true)) (off : True) (hi : i < 4096)
    (j₀ : AtIndex d t i (scanChoice true)) (off₁ : True) :
    QuotientInDomain.X86_64.Public (hitCtx c u) (hitCtx d v) := by
  refine ⟨?_,?_,?_,same.adx⟩
  · change u.rip = v.rip
    rw [a.push.pc,b.push.pc,same.base,same.adx]
  · change QuotientInDomain.X86_64.layoutAt u = QuotientInDomain.X86_64.layoutAt v
    rw [QuotientInDomain.X86_64.layoutAt,QuotientInDomain.X86_64.layoutAt,a.push.stack,b.push.stack,same.stack]
  · change QuotientInDomain.X86_64.request u = QuotientInDomain.X86_64.request v
    rw [a.hit_request i₀ off,b.hit_request j₀ off₁,same.req]

theorem Transit.hit_point (a : Transit c .hit s u es)
    (i₀ : AtIndex c s i (scanChoice true)) (off : True) (hi : i < 4096) :
    (hitCtx c u).point = (c.req.hit i).atZ (view s) := by
  have l := a.start.active.ready.layout
  have only := reserved l a.memory
  have eq : (hitCtx c u).req = (c.req.hit i) := a.hit_request i₀ off
  rw [QuotientInDomain.X86_64.Context.point,eq]
  exact congrArg FrInverse.decodeValue (only.root l hi)

theorem hit_returns (p : QuotientInDomain.X86_64.Result s t) : ChildReturn s t :=
  ⟨p.pc,p.stack,p.live,
    p.saved 0,
    p.saved 1,
    p.saved 2,
    p.saved 3,
    p.saved 4,
    p.saved 5⟩

end Crypto.Kzg.ProofImpl.X86_64
