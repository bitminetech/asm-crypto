import Proofs.KzgProofImpl.X86Installed
import Proofs.KzgProofImpl.X86Fits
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

variable {es : List (Event)}

open Crypto.Kzg.RootsOfUnity.Qualified.X86_64 (restrict restrict_scoped)

def evalOrigin (c : Context) (u : Cpu) : Evaluate.X86_64.Context := ⟨u,c.adx,c.auth⟩
def evalCtx (c : Context) (u : Cpu) : Evaluate.X86_64.Context :=
  ⟨u,c.adx,restrict c.auth (evalOrigin c u).scope⟩

theorem Transit.eval_resources (a : Transit c .evaluate s u es)
    (valid : c.req.eval.Canonical (view s))
    (ret : canonical (Edge.link c.base .evaluate) = true)
    (im : Evaluate.X86_64.Installed (evalCtx c u)) :
    Evaluate.X86_64.Resources (evalCtx c u) := by
  have b := a.push.active.ready
  have f := b.layout
  have z := a.eval_child
  have eq : Evaluate.X86_64.request u = c.req.eval := a.evaluate_request
  have e : (evalCtx c u).req = c.req.eval := eq
  have only := reserved f a.memory
  have data : c.req.eval.Canonical (view u) := (only.space f).shared.canonical f.valid valid
  have read (p) (h : Evaluate.available (evalCtx c u).req (evalCtx c u).frame p) : available c.req c.frame p := by
    rw [e] at h
    exact h.elim (fun x => .inl (f.eval_live x)) (fun x => .inr (f.child _ (z.area.inside _ x)))
  have write (p) (h : (evalCtx c u).frame.area.Contains p ∨ (evalCtx c u).req.writable p) : c.frame.area.Contains p ∨ c.req.writable p := by
    rw [e] at h
    exact h.elim (fun x => .inl (f.child _ (z.area.inside _ x))) (fun x => .inr (f.eval_writable x))
  have sh (p) (hp : (Region.mk (u.regs.get .rsp) 8).Contains p) : (evalCtx c u).scope.shared p :=
    .inr (.inr (.inr (.inr (.inr (.inr (.inr hp))))))
  have pin (j : Nat) (hj : j < 8) : (Region.mk (u.regs.get .rsp) 8).Contains (u.regs.get .rsp + BitVec.ofNat 64 j) := by
    rw [a.push.stack]
    exact caller_region_contains_offset _ (f.good.link (by change 8 ≤ 1488;decide)).valid j hj
  refine im.resources a.push.live ?_ ?_ ?_ ?_ ⟨?_,?_,?_⟩ (restrict_scoped c.auth (evalOrigin c u).scope)
  · rw [e];exact data
  · rw [e];exact a.eval_layout
  · intro p hp
    have m := b.read _ (read p hp)
    refine ⟨m.1,m.2,?_⟩
    rcases hp with (x|x)|x
    · exact .inl (.inl x)
    · exact .inr (.inr x)
    · exact .inr (.inl x)
  · intro p hp
    have m := b.write _ (write p hp)
    exact ⟨m.1,m.2,hp⟩
  · exact a.push.ret.symm ▸ ret
  · intro j hj
    have x := pin j hj
    have y := x
    rw [a.push.stack] at y
    have m := b.read _ (.inr (f.child _ ((f.good.link (by change 8 ≤ 1488;decide)).inside _ y)))
    rw [← a.push.stack] at m
    exact ⟨m.1,m.2,.inl (sh _ x)⟩
  · intro j hj no
    exact im.separate _ no.2 (sh _ (pin j hj))

def hitOrigin (c : Context) (u : Cpu) : QuotientInDomain.X86_64.Context := ⟨u,c.adx,c.auth⟩
def hitCtx (c : Context) (u : Cpu) : QuotientInDomain.X86_64.Context :=
  ⟨u,c.adx,restrict c.auth (hitOrigin c u).scope⟩

theorem Transit.hit_resources (a : Transit c .hit s u es)
    (i₀ : AtIndex c s i (scanChoice true)) (off : True) (hi : i < 4096)
    (valid : (c.req.hit i).Canonical (view s))
    (ret : canonical (Edge.link c.base .hit) = true)
    (im : QuotientInDomain.X86_64.Installed (hitCtx c u)) :
    QuotientInDomain.X86_64.Resources (hitCtx c u) := by
  have b := a.push.active.ready
  have f := b.layout
  have z := a.hit_child
  have eq : QuotientInDomain.X86_64.request u = (c.req.hit i) := a.hit_request i₀ off
  have e : (hitCtx c u).req = (c.req.hit i) := eq
  have only := reserved f a.memory
  have data : (c.req.hit i).Canonical (view u) := (only.args f hi valid).1
  have read (p) (h : QuotientInDomain.available (hitCtx c u).req (hitCtx c u).frame p) : available c.req c.frame p := by
    rw [e] at h
    exact h.elim (fun x => .inl (f.hit_live hi x)) (fun x => .inr (f.child _ (z.area.inside _ x)))
  have write (p) (h : (hitCtx c u).frame.area.Contains p ∨ (hitCtx c u).req.writable p) : c.frame.area.Contains p ∨ c.req.writable p := by
    rw [e] at h
    exact h.elim (fun x => .inl (f.child _ (z.area.inside _ x))) (fun x => .inr (f.hit_writable hi x))
  have sh (p) (hp : (Region.mk (u.regs.get .rsp) 8).Contains p) : (hitCtx c u).scope.shared p :=
    .inr (.inr (.inr (.inr (.inr (.inr (.inr hp))))))
  have pin (j : Nat) (hj : j < 8) : (Region.mk (u.regs.get .rsp) 8).Contains (u.regs.get .rsp + BitVec.ofNat 64 j) := by
    rw [a.push.stack]
    exact caller_region_contains_offset _ (f.good.link (by change 8 ≤ 1488;decide)).valid j hj
  refine im.resources a.push.live ?_ ?_ ?_ ?_ ⟨?_,?_,?_⟩ (restrict_scoped c.auth (hitOrigin c u).scope)
  · rw [e];exact data
  · rw [e];exact a.hit_layout hi
  · intro p hp
    have m := b.read _ (read p hp)
    refine ⟨m.1,m.2,?_⟩
    rcases hp with (x|x)|x
    · exact .inl (.inl x)
    · exact .inr (.inr x)
    · exact .inr (.inl x)
  · intro p hp
    have m := b.write _ (write p hp)
    exact ⟨m.1,m.2,hp⟩
  · exact a.push.ret.symm ▸ ret
  · intro j hj
    have x := pin j hj
    have y := x
    rw [a.push.stack] at y
    have m := b.read _ (.inr (f.child _ ((f.good.link (by change 8 ≤ 1488;decide)).inside _ y)))
    rw [← a.push.stack] at m
    exact ⟨m.1,m.2,.inl (sh _ x)⟩
  · intro j hj no
    exact im.separate _ no.2 (sh _ (pin j hj))

end Crypto.Kzg.ProofImpl.X86_64
