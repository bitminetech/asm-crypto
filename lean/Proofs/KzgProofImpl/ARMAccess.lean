import Proofs.KzgProofImpl.ARMInstalled
import Proofs.KzgProofImpl.ARMFits
namespace Crypto.Kzg.ProofImpl.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 6800000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
variable {c d : Context} {s t u v : State} {k : Site} {i : Nat} {op : Field} {x y : Fr}


set_option linter.unusedSimpArgs false
open Crypto.ARM64.Imported (caller_region_write caller_region_contains_offset)

variable {es : List (InstructionObservation)}

open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read restricted_write restricted_read64)
open Crypto.BlsFp12Mul.ARM64 (view_mem)
open Crypto.Kzg.BatchInverse (words)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

/-- Only child writes are narrowed. The caller already owns the enclosing read footprint. -/
def evalWindow (u : State) : BorrowScope where
  shared p := ¬((Evaluate.ARM64.layoutAt u).area.Contains p ∨ (Evaluate.ARM64.request u).writable p)
  exclusive p := (Evaluate.ARM64.layoutAt u).area.Contains p ∨ (Evaluate.ARM64.request u).writable p

noncomputable def evalCtx (u : State) : Evaluate.ARM64.Context := ⟨Crypto.BlsFp12Mul.ARM64.view (evalWindow u) u⟩

theorem eval_words (u : State) (r : Evaluate.Request) :
    r.inputs (evalCtx u).entry.mem = r.inputs u.mem := by
  suffices ∀ i n, words r.input (evalCtx u).entry.mem i n = words r.input u.mem i n from this 0 _
  intro i n
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [words,words,ih]
    simp only [residue,readLimbs,evalCtx,view_mem,restricted_read64]

theorem eval_canonical (u : State) (r : Evaluate.Request) (h : r.Canonical u.mem) :
    r.Canonical (evalCtx u).entry.mem := by
  constructor
  all_goals simp only [residue,readLimbs,evalCtx,view_mem,restricted_read64] <;>
    first | exact h.z | exact h.y | exact (show ∀ w ∈ r.inputs (evalCtx u).entry.mem, _ from by rw [eval_words];exact h.poly)

theorem Transit.eval_resources (a : Transit c .evaluate s u es)
    (valid : c.req.eval.Canonical (view s))
    (im : Evaluate.ARM64.Installed (evalCtx u)) :
    Evaluate.ARM64.Resources (evalCtx u) := by
  have b := a.push.active.ready
  have f := b.layout
  have z := a.eval_child
  have eq : Evaluate.ARM64.request u = c.req.eval := a.evaluate_request
  have e : (evalCtx u).req = c.req.eval := eq
  have only := reserved f a.memory
  have data : c.req.eval.Canonical (view u) := (only.space f).shared.canonical f.valid valid
  have read (p) (h : Evaluate.available (evalCtx u).req (evalCtx u).frame p) : available c.req c.frame p := by
    rw [e] at h
    exact h.elim (fun x => .inl (f.eval_live x)) (fun x => .inr (f.child _ (z.area.inside _ x)))
  have write (p) (h : (evalCtx u).frame.area.Contains p ∨ (evalCtx u).req.writable p) : c.frame.area.Contains p ∨ c.req.writable p := by
    rw [e] at h
    exact h.elim (fun x => .inl (f.child _ (z.area.inside _ x))) (fun x => .inr (f.eval_writable x))
  refine im.resources a.push.live ?_ ?_ ?_ ?_
  · rw [e];exact eval_canonical _ _ data
  · rw [e];exact a.eval_layout
  · intro p hp
    have m := b.read _ (read p hp)
    change (restrictMem (evalWindow u) u.mem).canRead p 1 = true
    rw [restricted_read]
    · exact m
    intro i hi
    exact (Classical.em _).symm
  · intro p hp
    change (restrictMem (evalWindow u) u.mem).canWrite p 1 = true
    rw [restricted_write]
    · exact b.write _ (write p hp)
    intro i hi
    obtain rfl : i = 0 := by omega
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero]
    exact hp

/-- Only child writes are narrowed. The caller already owns the enclosing read footprint. -/
def hitWindow (u : State) : BorrowScope where
  shared p := ¬((QuotientInDomain.ARM64.layoutAt u).area.Contains p ∨ (QuotientInDomain.ARM64.request u).writable p)
  exclusive p := (QuotientInDomain.ARM64.layoutAt u).area.Contains p ∨ (QuotientInDomain.ARM64.request u).writable p

noncomputable def hitCtx (u : State) : QuotientInDomain.ARM64.Context := ⟨Crypto.BlsFp12Mul.ARM64.view (hitWindow u) u⟩

theorem hit_words (u : State) (r : QuotientInDomain.Request) :
    r.inputs (hitCtx u).entry.mem = r.inputs u.mem := by
  suffices ∀ i n, words r.input (hitCtx u).entry.mem i n = words r.input u.mem i n from this 0 _
  intro i n
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [words,words,ih]
    simp only [residue,readLimbs,hitCtx,view_mem,restricted_read64]

theorem hit_canonical (u : State) (r : QuotientInDomain.Request) (h : r.Canonical u.mem) :
    r.Canonical (hitCtx u).entry.mem := by
  constructor
  all_goals simp only [residue,readLimbs,hitCtx,view_mem,restricted_read64] <;>
    first | exact h.z | exact h.y | exact (show ∀ w ∈ r.inputs (hitCtx u).entry.mem, _ from by rw [hit_words];exact h.poly)

theorem Transit.hit_resources (a : Transit c .hit s u es)
    (i₀ : AtIndex c s i (scanChoice true)) (off : s.readReg64 .x27 = (slot c.req.quotient i).base) (hi : i < 4096)
    (valid : (c.req.hit i).Canonical (view s))
    (im : QuotientInDomain.ARM64.Installed (hitCtx u)) :
    QuotientInDomain.ARM64.Resources (hitCtx u) := by
  have b := a.push.active.ready
  have f := b.layout
  have z := a.hit_child
  have eq : QuotientInDomain.ARM64.request u = (c.req.hit i) := a.hit_request i₀ off
  have e : (hitCtx u).req = (c.req.hit i) := eq
  have only := reserved f a.memory
  have data : (c.req.hit i).Canonical (view u) := (only.args f hi valid).1
  have read (p) (h : QuotientInDomain.available (hitCtx u).req (hitCtx u).frame p) : available c.req c.frame p := by
    rw [e] at h
    exact h.elim (fun x => .inl (f.hit_live hi x)) (fun x => .inr (f.child _ (z.area.inside _ x)))
  have write (p) (h : (hitCtx u).frame.area.Contains p ∨ (hitCtx u).req.writable p) : c.frame.area.Contains p ∨ c.req.writable p := by
    rw [e] at h
    exact h.elim (fun x => .inl (f.child _ (z.area.inside _ x))) (fun x => .inr (f.hit_writable hi x))
  refine im.resources a.push.live ?_ ?_ ?_ ?_
  · rw [e];exact hit_canonical _ _ data
  · rw [e];exact a.hit_layout hi
  · intro p hp
    have m := b.read _ (read p hp)
    change (restrictMem (hitWindow u) u.mem).canRead p 1 = true
    rw [restricted_read]
    · exact m
    intro i hi
    exact (Classical.em _).symm
  · intro p hp
    change (restrictMem (hitWindow u) u.mem).canWrite p 1 = true
    rw [restricted_write]
    · exact b.write _ (write p hp)
    intro i hi
    obtain rfl : i = 0 := by omega
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero]
    exact hp


end Crypto.Kzg.ProofImpl.ARM64
