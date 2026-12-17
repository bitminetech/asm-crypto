import Proofs.KzgProofImpl.RISCVAccess
namespace Crypto.Kzg.ProofImpl.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 6800000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.X25519.Invert.RISCV64 (Op observations execute scalar)
open Crypto.RISCV64.Linked (fragment_replay)
variable {c d : Context} {s t u v : CPU} {k : Site} {i : Nat} {op : Field} {x y : Fr}


set_option linter.unusedSimpArgs false
open Crypto.ARM64.Imported (caller_region_write caller_region_contains_offset)

variable {es fs : List (List Access)}
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.BlsFp6Mul.RISCV64 (view_mem)

theorem Transit.eval_public (a : Transit c .evaluate s u es) (b : Transit d .evaluate t v fs) (same : Public c d) :
    Evaluate.RISCV64.Public (evalCtx u) (evalCtx v) := by
  refine ⟨?_,?_,?_⟩
  · change u.pc = v.pc
    rw [a.push.pc,b.push.pc,same.base]
  · change Evaluate.RISCV64.layoutAt u = Evaluate.RISCV64.layoutAt v
    rw [Evaluate.RISCV64.layoutAt,Evaluate.RISCV64.layoutAt,a.push.stack,b.push.stack,same.stack]
  · change Evaluate.RISCV64.request u = Evaluate.RISCV64.request v
    rw [a.evaluate_request,b.evaluate_request,same.req]

theorem Transit.eval_point (a : Transit c .evaluate s u es) :
    (evalCtx u).point = c.req.eval.atZ (view s) := by
  have l := a.start.active.ready.layout
  have only := reserved l a.memory
  have eq : (evalCtx u).req = c.req.eval := a.evaluate_request
  rw [Evaluate.RISCV64.Context.point,eq]
  have r : c.req.eval.atZ (view (evalCtx u).entry) = c.req.eval.atZ (view u) := by
    simp only [Evaluate.Request.atZ,residue,readLimbs,view,evalCtx,Evaluate.RISCV64.restrictedCPU,view_mem,restricted_read64]
  rw [show Evaluate.RISCV64.view (evalCtx u).entry = view (evalCtx u).entry from rfl,r]
  exact ((only.space l).shared.eval l.valid).1

theorem eval_returns (p : Evaluate.RISCV64.Result s t) : ChildReturn s t :=
  ⟨p.pc,p.stack,
    p.saved 2,
    p.saved 3,
    p.saved 4,
    p.saved 5,
    p.saved 6,
    p.saved 7,
    p.saved 8,
    p.saved 9,
    p.saved 10⟩

theorem Transit.hit_public (a : Transit c .hit s u es) (b : Transit d .hit t v fs) (same : Public c d)
    (i₀ : AtIndex c s i (scanChoice true)) (off : s.reg 24#5 = BitVec.ofNat 64 (32 * i)) (hi : i < 4096)
    (j₀ : AtIndex d t i (scanChoice true)) (off₁ : t.reg 24#5 = BitVec.ofNat 64 (32 * i)) :
    QuotientInDomain.RISCV64.Public (hitCtx u) (hitCtx v) := by
  refine ⟨?_,?_,?_⟩
  · change u.pc = v.pc
    rw [a.push.pc,b.push.pc,same.base]
  · change QuotientInDomain.RISCV64.layoutAt u = QuotientInDomain.RISCV64.layoutAt v
    rw [QuotientInDomain.RISCV64.layoutAt,QuotientInDomain.RISCV64.layoutAt,a.push.stack,b.push.stack,same.stack]
  · change QuotientInDomain.RISCV64.request u = QuotientInDomain.RISCV64.request v
    rw [a.hit_request i₀ off,b.hit_request j₀ off₁,same.req]

theorem Transit.hit_point (a : Transit c .hit s u es)
    (i₀ : AtIndex c s i (scanChoice true)) (off : s.reg 24#5 = BitVec.ofNat 64 (32 * i)) (hi : i < 4096) :
    (hitCtx u).point = (c.req.hit i).atZ (view s) := by
  have l := a.start.active.ready.layout
  have only := reserved l a.memory
  have eq : (hitCtx u).req = (c.req.hit i) := a.hit_request i₀ off
  rw [QuotientInDomain.RISCV64.Context.point,eq]
  have r : (c.req.hit i).atZ (view (hitCtx u).entry) = (c.req.hit i).atZ (view u) := by
    simp only [QuotientInDomain.Request.atZ,residue,readLimbs,view,hitCtx,QuotientInDomain.RISCV64.restrictedCPU,view_mem,restricted_read64]
  rw [show QuotientInDomain.RISCV64.view (hitCtx u).entry = view (hitCtx u).entry from rfl,r]
  exact congrArg FrInverse.decodeValue (only.root l hi)

theorem hit_returns (p : QuotientInDomain.RISCV64.Result s t) : ChildReturn s t :=
  ⟨p.pc,p.stack,
    p.saved 2,
    p.saved 3,
    p.saved 4,
    p.saved 5,
    p.saved 6,
    p.saved 7,
    p.saved 8,
    p.saved 9,
    p.saved 10⟩

end Crypto.Kzg.ProofImpl.RISCV64
