import Proofs.KzgProofImpl.RISCVShadow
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

open Crypto.Kzg.BatchInverse (words)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

theorem Rel.available (h : Rel j u v mem) (p) (hp : available c.req c.frame p) :
    mem.canRead p 1 = u.mem.canRead p 1 :=
  h.read p (hp.elim (fun a => a.elim (fun x => .inl (.inl x)) (fun x => .inr (.inr x))) (fun x => .inr (.inl x)))

theorem Transit.eval_own (a : Transit c .evaluate s u es)
    : ∀ p, (Evaluate.RISCV64.sc u).exclusive p → j.area.exclusive p := by
  have b := a.push.active.ready
  have f := b.layout
  have z := a.eval_child
  have eq : Evaluate.RISCV64.request u = c.req.eval := a.evaluate_request
  have e : (evalCtx u).req = c.req.eval := eq
  intro p hp
  have write (p) (h : (evalCtx u).frame.area.Contains p ∨ (evalCtx u).req.writable p) : c.frame.area.Contains p ∨ c.req.writable p := by
    rw [e] at h
    exact h.elim (fun x => .inl (f.child _ (z.area.inside _ x))) (fun x => .inr (f.eval_writable x))
  exact write p hp

theorem eval_masked (u : CPU) (r : Evaluate.Request) :
    r.inputs (restrictMem b u.mem) = r.inputs u.mem := by
  suffices ∀ i n, words r.input (restrictMem b u.mem) i n = words r.input u.mem i n from this 0 _
  intro i n
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [words,words,ih]
    simp only [residue,readLimbs,restricted_read64]


theorem eval_transfer (x : CPU) (r : Evaluate.Request) :
    r.Canonical (restrictMem b x.mem) → r.Canonical x.mem := by
  intro h
  have inp := eval_masked (b := b) x r
  constructor
  · simpa only [residue,readLimbs,restricted_read64] using h.z
  · rw [← inp];exact h.poly

theorem eval_answer (x : CPU) (r : Evaluate.Request) :
    r.answer (restrictMem b x.mem) = r.answer x.mem := by
  rw [Evaluate.Request.answer,Evaluate.Request.answer,Evaluate.Request.polynomial,Evaluate.Request.polynomial,eval_masked]
  simp only [Evaluate.Request.atZ,residue,readLimbs,restricted_read64]

theorem Transit.eval_actual (a : Transit c .evaluate s u es)
    (r : Reached j fs u v m mem)
    (valid : c.req.eval.Canonical (view s))
    (ret : Edge.link c.base .evaluate &&& ~~~(1#64) = Edge.link c.base .evaluate)
    (im : Evaluate.RISCV64.Installed (evalCtx {u with mem := mem})) :
    Evaluate.RISCV64.Resources (evalCtx {u with mem := mem}) := by
  have b := a.push.active.ready
  have f := b.layout
  have z := a.eval_child
  have eq : Evaluate.RISCV64.request u = c.req.eval := a.evaluate_request
  have e : (evalCtx {u with mem := mem}).req = c.req.eval := eq
  have only := reserved f a.memory
  have data : c.req.eval.Canonical (view u) := (only.space f).shared.canonical f.valid valid
  have read (p) (h : Evaluate.available (evalCtx {u with mem := mem}).req (evalCtx {u with mem := mem}).frame p) : available c.req c.frame p := by
    rw [e] at h
    exact h.elim (fun x => .inl (f.eval_live x)) (fun x => .inr (f.child _ (z.area.inside _ x)))
  have write (p) (h : (evalCtx {u with mem := mem}).frame.area.Contains p ∨ (evalCtx {u with mem := mem}).req.writable p) : c.frame.area.Contains p ∨ c.req.writable p := by
    rw [e] at h
    exact h.elim (fun x => .inl (f.child _ (z.area.inside _ x))) (fun x => .inr (f.eval_writable x))
  have actual : c.req.eval.Canonical mem :=
    eval_transfer (b := j.area) {u with mem := mem} _ (r.held.data.stable.shared.canonical f.valid data)
  refine im.resources trivial ?_ ?_ ?_ ?_ ⟨?_⟩
  · rw [e];exact eval_canonical _ _ actual
  · rw [e];exact a.eval_layout
  · intro p hp
    have m := b.read _ (read p hp)
    change (restrictMem (Evaluate.RISCV64.sc {u with mem := mem}) mem).canRead p 1 = true
    rw [restricted_read]
    · exact (r.held.available p (read p hp)).trans m
    intro i hi
    obtain rfl : i = 0 := by omega
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero]
    rcases hp with (x|x)|x
    · exact .inl (.inr (.inl x))
    · exact .inr (.inr x)
    · exact .inr (.inl x)
  · intro p hp
    change (restrictMem (Evaluate.RISCV64.sc {u with mem := mem}) mem).canWrite p 1 = true
    rw [restricted_write]
    · exact (r.held.write p (write p hp)).trans (b.write _ (write p hp))
    intro i hi
    obtain rfl : i = 0 := by omega
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero]
    exact hp
  · change u.reg 1#5 &&& ~~~(1#64) = u.reg 1#5
    rw [a.push.ret]; exact ret


theorem Transit.hit_own (a : Transit c .hit s u es)
    (i₀ : AtIndex c s i (scanChoice true)) (off : s.reg 24#5 = BitVec.ofNat 64 (32 * i)) (hi : i < 4096)
    : ∀ p, (QuotientInDomain.RISCV64.sc u).exclusive p → j.area.exclusive p := by
  have b := a.push.active.ready
  have f := b.layout
  have z := a.hit_child
  have eq : QuotientInDomain.RISCV64.request u = (c.req.hit i) := a.hit_request i₀ off
  have e : (hitCtx u).req = (c.req.hit i) := eq
  intro p hp
  have write (p) (h : (hitCtx u).frame.area.Contains p ∨ (hitCtx u).req.writable p) : c.frame.area.Contains p ∨ c.req.writable p := by
    rw [e] at h
    exact h.elim (fun x => .inl (f.child _ (z.area.inside _ x))) (fun x => .inr (f.hit_writable hi x))
  exact write p hp

theorem hit_masked (u : CPU) (r : QuotientInDomain.Request) :
    r.inputs (restrictMem b u.mem) = r.inputs u.mem := by
  suffices ∀ i n, words r.input (restrictMem b u.mem) i n = words r.input u.mem i n from this 0 _
  intro i n
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [words,words,ih]
    simp only [residue,readLimbs,restricted_read64]


theorem hit_transfer (x : CPU) (r : QuotientInDomain.Request) :
    r.Canonical (restrictMem b x.mem) → r.Canonical x.mem := by
  intro h
  have inp := hit_masked (b := b) x r
  constructor
  · simpa only [residue,readLimbs,restricted_read64] using h.z
  · simpa only [residue,readLimbs,restricted_read64] using h.y
  · rw [← inp];exact h.poly

theorem hit_answer (x : CPU) (r : QuotientInDomain.Request) :
    r.answer (restrictMem b x.mem) = r.answer x.mem := by
  rw [QuotientInDomain.Request.answer,QuotientInDomain.Request.answer,hit_masked]
  simp only [QuotientInDomain.Request.atZ,residue,readLimbs,restricted_read64]

theorem Transit.hit_actual (a : Transit c .hit s u es)
    (i₀ : AtIndex c s i (scanChoice true)) (off : s.reg 24#5 = BitVec.ofNat 64 (32 * i)) (hi : i < 4096)
    (r : Reached j fs u v m mem)
    (valid : (c.req.hit i).Canonical (view s))
    (ret : Edge.link c.base .hit &&& ~~~(1#64) = Edge.link c.base .hit)
    (im : QuotientInDomain.RISCV64.Installed (hitCtx {u with mem := mem})) :
    QuotientInDomain.RISCV64.Resources (hitCtx {u with mem := mem}) := by
  have b := a.push.active.ready
  have f := b.layout
  have z := a.hit_child
  have eq : QuotientInDomain.RISCV64.request u = (c.req.hit i) := a.hit_request i₀ off
  have e : (hitCtx {u with mem := mem}).req = (c.req.hit i) := eq
  have only := reserved f a.memory
  have data : (c.req.hit i).Canonical (view u) := (only.args f hi valid).1
  have read (p) (h : QuotientInDomain.available (hitCtx {u with mem := mem}).req (hitCtx {u with mem := mem}).frame p) : available c.req c.frame p := by
    rw [e] at h
    exact h.elim (fun x => .inl (f.hit_live hi x)) (fun x => .inr (f.child _ (z.area.inside _ x)))
  have write (p) (h : (hitCtx {u with mem := mem}).frame.area.Contains p ∨ (hitCtx {u with mem := mem}).req.writable p) : c.frame.area.Contains p ∨ c.req.writable p := by
    rw [e] at h
    exact h.elim (fun x => .inl (f.child _ (z.area.inside _ x))) (fun x => .inr (f.hit_writable hi x))
  have actual : (c.req.hit i).Canonical mem :=
    hit_transfer (b := j.area) {u with mem := mem} _ (r.held.data.args f hi data).1
  refine im.resources trivial ?_ ?_ ?_ ?_ ⟨?_⟩
  · rw [e];exact hit_canonical _ _ actual
  · rw [e];exact a.hit_layout hi
  · intro p hp
    have m := b.read _ (read p hp)
    change (restrictMem (QuotientInDomain.RISCV64.sc {u with mem := mem}) mem).canRead p 1 = true
    rw [restricted_read]
    · exact (r.held.available p (read p hp)).trans m
    intro i hi
    obtain rfl : i = 0 := by omega
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero]
    rcases hp with (x|x)|x
    · exact .inl (.inr (.inl x))
    · exact .inr (.inr x)
    · exact .inr (.inl x)
  · intro p hp
    change (restrictMem (QuotientInDomain.RISCV64.sc {u with mem := mem}) mem).canWrite p 1 = true
    rw [restricted_write]
    · exact (r.held.write p (write p hp)).trans (b.write _ (write p hp))
    intro i hi
    obtain rfl : i = 0 := by omega
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero]
    exact hp
  · change u.reg 1#5 &&& ~~~(1#64) = u.reg 1#5
    rw [a.push.ret]; exact ret



end Crypto.Kzg.ProofImpl.RISCV64
