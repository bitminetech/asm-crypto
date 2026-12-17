import Proofs.KzgProofImpl.RISCVInstalled
import Proofs.KzgProofImpl.RISCVFits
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

variable {es : List (List Access)}

open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read restricted_write restricted_read64 view_mem)
open Crypto.Kzg.BatchInverse (words)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

noncomputable def evalCtx (u : CPU) : Evaluate.RISCV64.Context := ⟨Evaluate.RISCV64.restrictedCPU (Evaluate.RISCV64.sc u) u⟩

theorem eval_words (u : CPU) (r : Evaluate.Request) :
    r.inputs (evalCtx u).entry.mem = r.inputs u.mem := by
  suffices ∀ i n, words r.input (evalCtx u).entry.mem i n = words r.input u.mem i n from this 0 _
  intro i n
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [words,words,ih]
    simp only [residue,readLimbs,evalCtx,Evaluate.RISCV64.restrictedCPU,view_mem,restricted_read64]

theorem eval_canonical (u : CPU) (r : Evaluate.Request) (h : r.Canonical u.mem) :
    r.Canonical (evalCtx u).entry.mem := by
  constructor
  all_goals simp only [residue,readLimbs,evalCtx,Evaluate.RISCV64.restrictedCPU,view_mem,restricted_read64] <;>
    first | exact h.z | exact h.y | exact (show ∀ w ∈ r.inputs (evalCtx u).entry.mem, _ from by rw [eval_words];exact h.poly)

theorem Transit.eval_resources (a : Transit c .evaluate s u es)
    (valid : c.req.eval.Canonical (view s))
    (ret : Edge.link c.base .evaluate &&& ~~~(1#64) = Edge.link c.base .evaluate)
    (im : Evaluate.RISCV64.Installed (evalCtx u)) :
    Evaluate.RISCV64.Resources (evalCtx u) := by
  have b := a.push.active.ready
  have f := b.layout
  have z := a.eval_child
  have eq : Evaluate.RISCV64.request u = c.req.eval := a.evaluate_request
  have e : (evalCtx u).req = c.req.eval := eq
  have only := reserved f a.memory
  have data : c.req.eval.Canonical (view u) := (only.space f).shared.canonical f.valid valid
  have read (p) (h : Evaluate.available (evalCtx u).req (evalCtx u).frame p) : available c.req c.frame p := by
    rw [e] at h
    exact h.elim (fun x => .inl (f.eval_live x)) (fun x => .inr (f.child _ (z.area.inside _ x)))
  have write (p) (h : (evalCtx u).frame.area.Contains p ∨ (evalCtx u).req.writable p) : c.frame.area.Contains p ∨ c.req.writable p := by
    rw [e] at h
    exact h.elim (fun x => .inl (f.child _ (z.area.inside _ x))) (fun x => .inr (f.eval_writable x))
  refine im.resources trivial ?_ ?_ ?_ ?_ ⟨?_⟩
  · rw [e];exact eval_canonical _ _ data
  · rw [e];exact a.eval_layout
  · intro p hp
    have m := b.read _ (read p hp)
    change (restrictMem (Evaluate.RISCV64.sc u) u.mem).canRead p 1 = true
    rw [restricted_read]
    · exact m
    intro i hi
    obtain rfl : i = 0 := by omega
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero]
    rcases hp with (x|x)|x
    · exact .inl (.inr (.inl x))
    · exact .inr (.inr x)
    · exact .inr (.inl x)
  · intro p hp
    change (restrictMem (Evaluate.RISCV64.sc u) u.mem).canWrite p 1 = true
    rw [restricted_write]
    · exact b.write _ (write p hp)
    intro i hi
    obtain rfl : i = 0 := by omega
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero]
    exact hp
  · change u.reg 1#5 &&& ~~~(1#64) = u.reg 1#5
    rw [a.push.ret]; exact ret

noncomputable def hitCtx (u : CPU) : QuotientInDomain.RISCV64.Context := ⟨QuotientInDomain.RISCV64.restrictedCPU (QuotientInDomain.RISCV64.sc u) u⟩

theorem hit_words (u : CPU) (r : QuotientInDomain.Request) :
    r.inputs (hitCtx u).entry.mem = r.inputs u.mem := by
  suffices ∀ i n, words r.input (hitCtx u).entry.mem i n = words r.input u.mem i n from this 0 _
  intro i n
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [words,words,ih]
    simp only [residue,readLimbs,hitCtx,QuotientInDomain.RISCV64.restrictedCPU,view_mem,restricted_read64]

theorem hit_canonical (u : CPU) (r : QuotientInDomain.Request) (h : r.Canonical u.mem) :
    r.Canonical (hitCtx u).entry.mem := by
  constructor
  all_goals simp only [residue,readLimbs,hitCtx,QuotientInDomain.RISCV64.restrictedCPU,view_mem,restricted_read64] <;>
    first | exact h.z | exact h.y | exact (show ∀ w ∈ r.inputs (hitCtx u).entry.mem, _ from by rw [hit_words];exact h.poly)

theorem Transit.hit_resources (a : Transit c .hit s u es)
    (i₀ : AtIndex c s i (scanChoice true)) (off : s.reg 24#5 = BitVec.ofNat 64 (32 * i)) (hi : i < 4096)
    (valid : (c.req.hit i).Canonical (view s))
    (ret : Edge.link c.base .hit &&& ~~~(1#64) = Edge.link c.base .hit)
    (im : QuotientInDomain.RISCV64.Installed (hitCtx u)) :
    QuotientInDomain.RISCV64.Resources (hitCtx u) := by
  have b := a.push.active.ready
  have f := b.layout
  have z := a.hit_child
  have eq : QuotientInDomain.RISCV64.request u = (c.req.hit i) := a.hit_request i₀ off
  have e : (hitCtx u).req = (c.req.hit i) := eq
  have only := reserved f a.memory
  have data : (c.req.hit i).Canonical (view u) := (only.args f hi valid).1
  have read (p) (h : QuotientInDomain.available (hitCtx u).req (hitCtx u).frame p) : available c.req c.frame p := by
    rw [e] at h
    exact h.elim (fun x => .inl (f.hit_live hi x)) (fun x => .inr (f.child _ (z.area.inside _ x)))
  have write (p) (h : (hitCtx u).frame.area.Contains p ∨ (hitCtx u).req.writable p) : c.frame.area.Contains p ∨ c.req.writable p := by
    rw [e] at h
    exact h.elim (fun x => .inl (f.child _ (z.area.inside _ x))) (fun x => .inr (f.hit_writable hi x))
  refine im.resources trivial ?_ ?_ ?_ ?_ ⟨?_⟩
  · rw [e];exact hit_canonical _ _ data
  · rw [e];exact a.hit_layout hi
  · intro p hp
    have m := b.read _ (read p hp)
    change (restrictMem (QuotientInDomain.RISCV64.sc u) u.mem).canRead p 1 = true
    rw [restricted_read]
    · exact m
    intro i hi
    obtain rfl : i = 0 := by omega
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero]
    rcases hp with (x|x)|x
    · exact .inl (.inr (.inl x))
    · exact .inr (.inr x)
    · exact .inr (.inl x)
  · intro p hp
    change (restrictMem (QuotientInDomain.RISCV64.sc u) u.mem).canWrite p 1 = true
    rw [restricted_write]
    · exact b.write _ (write p hp)
    intro i hi
    obtain rfl : i = 0 := by omega
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero]
    exact hp
  · change u.reg 1#5 &&& ~~~(1#64) = u.reg 1#5
    rw [a.push.ret]; exact ret

end Crypto.Kzg.ProofImpl.RISCV64
