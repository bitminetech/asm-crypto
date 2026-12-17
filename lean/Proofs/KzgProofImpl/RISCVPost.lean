import Proofs.KzgProofImpl.RISCVGranted
namespace Crypto.Kzg.ProofImpl.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 520000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.X25519.Invert.RISCV64 (Op observations execute scalar)
open Crypto.RISCV64.Linked (fragment_replay)
variable {c d : Context} {s t u v : CPU} {k : Site} {i : Nat} {op : Field} {x y : Fr}


set_option linter.unusedSimpArgs false
open Crypto.ARM64.Imported (caller_region_write caller_region_contains_offset)

open Crypto.RISCV64 (Addr MemorySchedule memoryEvent BorrowAgreement)
open Crypto.RISCV64.SailPort
open Crypto.RISCV64.Linked (Loaded Replay)
open Crypto.BlsFp6Mul.RISCV64 (restricted_scope restrictMem restrictPerm view_mem view_register restricted_read64 restricted_read restricted_write)
open Crypto.BlsG1Mul.Standard.RISCV64 (restore_replay)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.Kzg.Evaluate.RISCV64 (restrictedCPU owned_cells)
open Crypto.Kzg.Evaluate.RISCV64.DomainSerial (Flags)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (canExec_cells_eq)
variable {es fs gs : List (List Access)} {m n : Machine} {mem : Arm64.Memory} {a : Edge}

variable {j : Session c} {k' : Session d} {b : BorrowScope} {base : Addr}
open Crypto.Kzg.Domain.Qualified.RISCV64 (Call)

open Crypto.P256.ModAdd.ARM64 (readLimbs)

theorem eval_joined {base' : Addr} {x : Evaluate.RISCV64.Caller base} {y : Evaluate.RISCV64.Caller base'}
    (a : x.Environment) (b : y.Environment) (eq : base = base')
    (same : Evaluate.RISCV64.Public x.ctx y.ctx) (point : x.ctx.point = y.ctx.point) :
    ∃ u v es, es.length ≤ Evaluate.RISCV64.instructionBound x.ctx ∧ Evaluate.RISCV64.Execution x a es u ∧
      Evaluate.RISCV64.Execution y b es v ∧ Evaluate.RISCV64.ScheduledResult x u ∧ Evaluate.RISCV64.ScheduledResult y v ∧
      Evaluate.RISCV64.Allowed x es ∧ Evaluate.RISCV64.Allowed y es := by
  subst base'
  exact Evaluate.RISCV64.joined a b ⟨same,point⟩

theorem Transit.eval_point_actual (a : Transit c .evaluate s u fs)
    (r : Reached j es u v m mem) :
    (evalCtx {u with mem := mem}).point = c.req.eval.atZ (view s) := by
  have l := a.start.active.ready.layout
  have eq : (evalCtx {u with mem := mem}).req = c.req.eval := a.evaluate_request
  have masked : (evalCtx {u with mem := mem}).point = c.req.eval.atZ (restrictMem j.area mem) := by
    rw [Evaluate.RISCV64.Context.point,eq]
    simp only [Evaluate.Request.atZ,residue,readLimbs,Evaluate.RISCV64.view,evalCtx,Evaluate.RISCV64.restrictedCPU,view_mem,restricted_read64]
  have root : c.req.eval.atZ (restrictMem j.area mem) = c.req.eval.atZ u.mem :=
    (r.held.data.stable.shared.eval l.valid).1
  have start := reserved l a.memory
  exact masked.trans (root.trans ((start.space l).shared.eval l.valid).1)

theorem Transit.eval_result (a : Transit c .evaluate s u fs)
    (r : Reached j es u v m mem) (valid : c.req.eval.Canonical (view s))
    (sub : RegionMap j (Evaluate.RISCV64.sc {u with mem := mem}))
    (res : Evaluate.RISCV64.Result {u with mem := mem} t) :
    Evaluate.RISCV64.Result u (shadow j (Evaluate.RISCV64.sc {u with mem := mem}) v t) := by
  have l := a.push.active.ready.layout
  let w := shadow j (Evaluate.RISCV64.sc {u with mem := mem}) v t
  have before := reserved l a.memory
  have ans : c.req.eval.answer mem = c.req.eval.answer u.mem :=
    (eval_answer (b := j.area) {u with mem := mem} c.req.eval).symm.trans
      (r.held.data.eval l.valid)
  refine ⟨?_,res.status,res.pc,res.stack,res.saved⟩
  have value := res.output
  change residue t.mem (Evaluate.RISCV64.request u).result = FrInverse.encodeValue ((Evaluate.RISCV64.request u).answer mem) at value
  rewrite [a.evaluate_request,ans] at value
  change residue w.mem (Evaluate.RISCV64.request u).result = FrInverse.encodeValue ((Evaluate.RISCV64.request u).answer (view u))
  rewrite [a.evaluate_request]
  have out := scalar_same (m := w.mem) (n := t.mem) l.valid.eval.result rfl
    (fun p hp => sub.inside (.inr (.inr (show (Evaluate.RISCV64.request u).dest.Contains p by rw [a.evaluate_request];exact hp))))
  simp only [Evaluate.Request.dest] at out
  exact out.trans value

theorem Transit.eval_progress (a : Transit c .evaluate s u fs)
    (r : Reached j es u v m mem) (im : ImageFacts j) (valid : c.req.eval.Canonical (view s))
    (run : Evaluate.RISCV64.Execution (a.eval_call r im valid)
      (evalEnv _ (a.eval_map r im) es.length) gs t)
    (res : Evaluate.RISCV64.ScheduledResult (a.eval_call r im valid) t)
    (ok : Evaluate.RISCV64.Allowed (a.eval_call r im valid) gs) :
    ∃ w, Progress j (es ++ gs) w ∧ ReturnFrame c.req c.frame (view u) (view w) c.req.eval.writable ∧
      Evaluate.RISCV64.Result u w ∧ Active c w := by
  let call := a.eval_call r im valid
  have sub := a.eval_map r im
  let w := shadow j (Evaluate.RISCV64.sc {u with mem := mem}) v t
  have out (p : Addr) (hp : j.area.protected p) (no : ¬(Evaluate.RISCV64.sc {u with mem := mem}).exclusive p) :
      t.mem.cells p = mem.cells p :=
    Outer.Evaluate_outside run ok p (fun k y => (j.schedule.preserves (es.length + k) y p hp).symm) no
  have flags (p : Addr) (hp : j.area.protected p) : Flags p mem t.mem :=
    ScheduledFlags.EvaluateRun.flags run p (fun k y => (j.schedule.preserves (es.length + k) y p hp).symm)
  have frame := a.eval_frame (t := w)
    (fun p x y => r.held.outside (b := Evaluate.RISCV64.sc {u with mem := mem}) (fun z => z.elim x y))
  have stable := frame.keep a.push.active.ready.layout
    (fun _ x => a.push.active.ready.layout.eval_writable x)
  obtain ⟨fin,path,state,sys⟩ := ScheduledFlags.EvaluateRun.anchor run
  have hist : History j (es ++ gs) fin t := .evaluate call r.path sub path
  exact ⟨w,r.next sub out hist (sub.allowed ok) state sys res.gp res.tp,frame,
    a.eval_result r valid sub res.toResult,r.held.active sub a.push.active flags stable⟩

#print axioms Transit.eval_progress

theorem hit_joined {base' : Addr} {x : QuotientInDomain.RISCV64.Caller base} {y : QuotientInDomain.RISCV64.Caller base'}
    (a : x.Environment) (b : y.Environment) (eq : base = base')
    (same : QuotientInDomain.RISCV64.Public x.ctx y.ctx) (point : x.ctx.point = y.ctx.point) :
    ∃ u v es, es.length ≤ QuotientInDomain.RISCV64.instructionBound x.ctx ∧ QuotientInDomain.RISCV64.Execution x a es u ∧
      QuotientInDomain.RISCV64.Execution y b es v ∧ QuotientInDomain.RISCV64.ScheduledResult x u ∧ QuotientInDomain.RISCV64.ScheduledResult y v ∧
      QuotientInDomain.RISCV64.Allowed x es ∧ QuotientInDomain.RISCV64.Allowed y es := by
  subst base'
  exact QuotientInDomain.RISCV64.joined a b ⟨same,point⟩

theorem Transit.hit_point_actual (a : Transit c .hit s u fs) (idx : AtIndex c s i (scanChoice true)) (off : s.reg 24#5 = BitVec.ofNat 64 (32 * i)) (hi : i < 4096)
    (r : Reached j es u v m mem) :
    (hitCtx {u with mem := mem}).point = (c.req.hit i).atZ (view s) := by
  have l := a.start.active.ready.layout
  have eq : (hitCtx {u with mem := mem}).req = (c.req.hit i) := (a.hit_request idx off)
  have masked : (hitCtx {u with mem := mem}).point = (c.req.hit i).atZ (restrictMem j.area mem) := by
    rw [QuotientInDomain.RISCV64.Context.point,eq]
    simp only [QuotientInDomain.Request.atZ,residue,readLimbs,QuotientInDomain.RISCV64.view,hitCtx,QuotientInDomain.RISCV64.restrictedCPU,view_mem,restricted_read64]
  have root : (c.req.hit i).atZ (restrictMem j.area mem) = (c.req.hit i).atZ u.mem :=
    congrArg FrInverse.decodeValue (r.held.data.root l hi)
  have start := reserved l a.memory
  exact masked.trans (root.trans (congrArg FrInverse.decodeValue (start.root l hi)))

theorem Transit.hit_result (a : Transit c .hit s u fs) (idx : AtIndex c s i (scanChoice true)) (off : s.reg 24#5 = BitVec.ofNat 64 (32 * i)) (hi : i < 4096)
    (r : Reached j es u v m mem) (valid : (c.req.hit i).Canonical (view s))
    (sub : RegionMap j (QuotientInDomain.RISCV64.sc {u with mem := mem}))
    (res : QuotientInDomain.RISCV64.Result {u with mem := mem} t) :
    QuotientInDomain.RISCV64.Result u (shadow j (QuotientInDomain.RISCV64.sc {u with mem := mem}) v t) := by
  have l := a.push.active.ready.layout
  let w := shadow j (QuotientInDomain.RISCV64.sc {u with mem := mem}) v t
  have before := reserved l a.memory
  have ans : (c.req.hit i).answer mem = (c.req.hit i).answer u.mem :=
    (hit_answer (b := j.area) {u with mem := mem} (c.req.hit i)).symm.trans
      (r.held.data.args l hi (before.args l hi valid).1).2
  refine ⟨?_,res.status,res.pc,res.stack,res.saved⟩
  have value := res.output
  change residue t.mem (QuotientInDomain.RISCV64.request u).result = (QuotientInDomain.RISCV64.request u).answer mem at value
  rewrite [(a.hit_request idx off),ans] at value
  change residue w.mem (QuotientInDomain.RISCV64.request u).result = (QuotientInDomain.RISCV64.request u).answer (view u)
  rewrite [(a.hit_request idx off)]
  have out := scalar_same (m := w.mem) (n := t.mem) (l.valid.hit hi).result rfl
    (fun p hp => sub.inside (.inr (.inr (show (QuotientInDomain.RISCV64.request u).dest.Contains p by rw [(a.hit_request idx off)];exact hp))))
  simp only [QuotientInDomain.Request.dest] at out
  exact out.trans value

theorem Transit.hit_progress (a : Transit c .hit s u fs) (idx : AtIndex c s i (scanChoice true)) (off : s.reg 24#5 = BitVec.ofNat 64 (32 * i)) (hi : i < 4096)
    (r : Reached j es u v m mem) (im : ImageFacts j) (valid : (c.req.hit i).Canonical (view s))
    (run : QuotientInDomain.RISCV64.Execution (a.hit_call idx off hi r im valid)
      (hitEnv _ (a.hit_map idx off hi r im) es.length) gs t)
    (res : QuotientInDomain.RISCV64.ScheduledResult (a.hit_call idx off hi r im valid) t)
    (ok : QuotientInDomain.RISCV64.Allowed (a.hit_call idx off hi r im valid) gs) :
    ∃ w, Progress j (es ++ gs) w ∧ ReturnFrame c.req c.frame (view u) (view w) (c.req.hit i).writable ∧
      QuotientInDomain.RISCV64.Result u w ∧ Active c w := by
  let call := a.hit_call idx off hi r im valid
  have sub := a.hit_map idx off hi r im
  let w := shadow j (QuotientInDomain.RISCV64.sc {u with mem := mem}) v t
  have out (p : Addr) (hp : j.area.protected p) (no : ¬(QuotientInDomain.RISCV64.sc {u with mem := mem}).exclusive p) :
      t.mem.cells p = mem.cells p :=
    Outer.QuotientInDomain_outside run ok p (fun k y => (j.schedule.preserves (es.length + k) y p hp).symm) no
  have flags (p : Addr) (hp : j.area.protected p) : Flags p mem t.mem :=
    ScheduledFlags.QuotientInDomainRun.flags run p (fun k y => (j.schedule.preserves (es.length + k) y p hp).symm)
  have frame := a.hit_frame (t := w) idx off hi
    (fun p x y => r.held.outside (b := QuotientInDomain.RISCV64.sc {u with mem := mem}) (fun z => z.elim x y))
  have stable := frame.keep a.push.active.ready.layout
    (fun _ x => a.push.active.ready.layout.hit_writable hi x)
  obtain ⟨fin,path,state,sys⟩ := ScheduledFlags.QuotientInDomainRun.anchor run
  have hist : History j (es ++ gs) fin t := .hit call r.path sub path
  exact ⟨w,r.next sub out hist (sub.allowed ok) state sys res.gp res.tp,frame,
    a.hit_result idx off hi r valid sub res.toResult,r.held.active sub a.push.active flags stable⟩

#print axioms Transit.hit_progress

end Crypto.Kzg.ProofImpl.RISCV64
