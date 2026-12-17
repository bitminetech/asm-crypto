import Proofs.KzgProofImpl.X86Granted
namespace Crypto.Kzg.ProofImpl.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 300000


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

theorem Transit.eval_result (a : Transit c .evaluate s u fs)
    (r : Reached j es u m)
    (ans : c.req.eval.answer (byteView m) = c.req.eval.answer (view u))
    (res : Evaluate.X86_64.Result {u with mem := m} t) :
    Evaluate.X86_64.Result u (overlay j u t) := by
  have l := a.push.active.ready.layout
  have link := r.held.link l a.push.stack
  refine ⟨?_,res.status,res.pc.trans link,res.stack,res.live,res.saved⟩
  have value := res.output
  change residue (view t) (Evaluate.X86_64.request u).result = FrInverse.encodeValue ((Evaluate.X86_64.request u).answer (byteView m)) at value
  rewrite [a.evaluate_request,ans] at value
  change residue (view (overlay j u t)) (Evaluate.X86_64.request u).result =
    FrInverse.encodeValue ((Evaluate.X86_64.request u).answer (view u))
  rewrite [a.evaluate_request]
  have hh := scalar_same (m := view (overlay j u t)) (n := view t) l.valid.eval.result rfl
    (fun p hp => same_cells (overlay_in j u t p (.inr (.inr (l.eval_writable (.inr hp))))))
  simp only [Evaluate.Request.dest] at hh
  exact hh.trans value

theorem Transit.eval_progress (a : Transit c .evaluate s u fs)
    (r : Reached j es u m) (sub : RegionMap j (evalCtx c {u with mem := m}).scope)
    (ans : c.req.eval.answer (byteView m) = c.req.eval.answer (view u))
    (run : Evaluate.X86_64.Scheduled (evalCtx c {u with mem := m}) (sub.shift es.length) gs t)
    (res : Evaluate.X86_64.Outcome (evalCtx c {u with mem := m}) t)
    (ok : Evaluate.X86_64.Allowed (evalCtx c {u with mem := m}) gs) :
    Progress j (es ++ gs) (overlay j u t) ∧
    ReturnFrame c.req c.frame (view u) (view (overlay j u t)) c.req.eval.writable ∧
    Evaluate.X86_64.Result u (overlay j u t) ∧ Active c (overlay j u t) := by
  have l := a.push.active.ready.layout
  have out (p : Val) (hp : j.area.protected p) (no : ¬(evalCtx c {u with mem := m}).scope.exclusive p) :
      t.mem.read p = m.read p :=
    Outer.Evaluate_outside run p (fun k v => j.env.keeps (es.length + k) v p hp) no
  have frame := a.eval_frame (t := overlay j u t)
    (fun p x y => overlay_frame r.held sub out p (fun z => z.elim x y))
  have stable := frame.keep l (fun _ x => l.eval_writable x)
  refine ⟨r.next (.evaluate r.path sub run) (sub.allowed ok) res.platform stable,frame,
    a.eval_result r ans res.toResult,a.push.active.resume_overlay stable⟩

theorem Transit.hit_result (a : Transit c .hit s u fs) (idx : AtIndex c s i (scanChoice true)) (hi : i < 4096)
    (r : Reached j es u m)
    (ans : (c.req.hit i).answer (byteView m) = (c.req.hit i).answer (view u))
    (res : QuotientInDomain.X86_64.Result {u with mem := m} t) :
    QuotientInDomain.X86_64.Result u (overlay j u t) := by
  have l := a.push.active.ready.layout
  have link := r.held.link l a.push.stack
  refine ⟨?_,res.status,res.pc.trans link,res.stack,res.live,res.saved⟩
  have value := res.output
  change residue (view t) (QuotientInDomain.X86_64.request u).result = (QuotientInDomain.X86_64.request u).answer (byteView m) at value
  rewrite [(a.hit_request idx trivial),ans] at value
  change residue (view (overlay j u t)) (QuotientInDomain.X86_64.request u).result =
    (QuotientInDomain.X86_64.request u).answer (view u)
  rewrite [(a.hit_request idx trivial)]
  have hh := scalar_same (m := view (overlay j u t)) (n := view t) (l.valid.hit hi).result rfl
    (fun p hp => same_cells (overlay_in j u t p (.inr (.inr (l.hit_writable hi (.inr hp))))))
  simp only [QuotientInDomain.Request.dest] at hh
  exact hh.trans value

theorem Transit.hit_progress (a : Transit c .hit s u fs) (idx : AtIndex c s i (scanChoice true)) (hi : i < 4096)
    (r : Reached j es u m) (sub : RegionMap j (hitCtx c {u with mem := m}).scope)
    (ans : (c.req.hit i).answer (byteView m) = (c.req.hit i).answer (view u))
    (run : QuotientInDomain.X86_64.Scheduled (hitCtx c {u with mem := m}) (sub.shift es.length) gs t)
    (res : QuotientInDomain.X86_64.Outcome (hitCtx c {u with mem := m}) t)
    (ok : QuotientInDomain.X86_64.Allowed (hitCtx c {u with mem := m}) gs) :
    Progress j (es ++ gs) (overlay j u t) ∧
    ReturnFrame c.req c.frame (view u) (view (overlay j u t)) (c.req.hit i).writable ∧
    QuotientInDomain.X86_64.Result u (overlay j u t) ∧ Active c (overlay j u t) := by
  have l := a.push.active.ready.layout
  have out (p : Val) (hp : j.area.protected p) (no : ¬(hitCtx c {u with mem := m}).scope.exclusive p) :
      t.mem.read p = m.read p :=
    Outer.QuotientInDomain_outside run p (fun k v => j.env.keeps (es.length + k) v p hp) no
  have frame := a.hit_frame (t := overlay j u t) idx trivial hi
    (fun p x y => overlay_frame r.held sub out p (fun z => z.elim x y))
  have stable := frame.keep l (fun _ x => l.hit_writable hi x)
  refine ⟨r.next (.hit r.path sub run) (sub.allowed ok) res.platform stable,frame,
    a.hit_result idx hi r ans res.toResult,a.push.active.resume_overlay stable⟩

end Crypto.Kzg.ProofImpl.X86_64
