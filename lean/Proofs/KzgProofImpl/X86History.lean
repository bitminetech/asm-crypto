import Proofs.KzgG1Lincomb.X86Equal
import Proofs.KzgProofImpl.X86Session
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

abbrev domBase (c : Context) := Edge.receiver c.adx c.base .domain
abbrev domScope (c : Context) (u : Cpu) := Domain.Qualified.X86_64.scope c.profile (domBase c) u

structure ImageFacts (j : Session c) : Prop where
  target : ∀ k, Edge.Target c k
  ret : ∀ k, canonical (Edge.link c.base k) = true
  eval : ∀ u : Cpu, u.rip = Edge.receiver c.adx c.base .evaluate → u.regs.get .rsp = c.frame.low - 8#64 →
    Evaluate.X86_64.request u = c.req.eval → Loaded j u →
    Evaluate.X86_64.Installed (evalCtx c u) ∧
    ∀ p, (evalCtx c u).scope.shared p → j.area.protected p
  hit : ∀ (u : Cpu) (i : Nat), i < 4096 →
    u.rip = Edge.receiver c.adx c.base .hit → u.regs.get .rsp = c.frame.low - 8#64 →
    QuotientInDomain.X86_64.request u = c.req.hit i → Loaded j u →
    QuotientInDomain.X86_64.Installed (hitCtx c u) ∧
    ∀ p, (hitCtx c u).scope.shared p → j.area.protected p
  domain : ∀ u : Cpu, u.rip = domBase c → u.regs.get .rsp = c.frame.low - 8#64 →
    u.regs.get .rdi = c.req.work → Loaded j u →
    StaticMap c.auth c.profile (domBase c) u ∧
    ∀ p, (domScope c u).shared p → j.area.protected p

def linearAuth (c : Context) (u : Cpu) : Authority where
  readable := c.auth.readable
  writable p := c.auth.writable p ∧ ((G1Lincomb.X86_64.layoutAt u).area.Contains p ∨ c.req.combination.writable p)
  executable := c.auth.executable

inductive History (j : Session c) : List Event → Cpu → Prop where
  | start : History j [] c.entry
  | localPath {es u fs t} (before : History j es u)
      (path : Schedule c.adx c.base c.auth j.env es.length u fs t) :
      History j (es ++ fs) t
  | evaluate {es u fs t} (before : History j es u) (sub : RegionMap j (evalCtx c u).scope)
      (run : Evaluate.X86_64.Scheduled (evalCtx c u) (sub.shift es.length) fs t) :
      History j (es ++ fs) t
  | hit {es u fs t} (before : History j es u) (sub : RegionMap j (hitCtx c u).scope)
      (run : QuotientInDomain.X86_64.Scheduled (hitCtx c u) (sub.shift es.length) fs t) :
      History j (es ++ fs) t
  | domain {es fs t} (call : Call c.profile (domBase c)) (before : History j es call.cpu)
      (sub : RegionMap j (domScope c call.cpu))
      (run : Domain.Qualified.X86_64.Scheduled call (sub.shift es.length) fs t) :
      History j (es ++ fs) t

  | linear {es fs u t} (before : History j es u)
      (run : G1Lincomb.X86_64.Schedule c.adx u.rip (linearAuth c u) j.env es.length u fs t) :
      History j (es ++ fs) t

structure Reached (j : Session c) (es : List Event) (u : Cpu) (m : Mem) : Prop where
  path : History j es {u with mem := m}
  allowed : Allowed j es
  held : Held j u m
  frame : Unchanged c.req c.frame (view c.entry) (view u)
  platform : abiPlatform u = abiPlatform c.entry

def Progress (j : Session c) (es : List Event) (u : Cpu) := ∃ m, Reached j es u m

theorem Allowed.append (h : Allowed j es) (g : Allowed j fs) : Allowed j (es ++ fs) :=
  fun e he => (List.mem_append.mp he).elim (h e) (g e)

theorem Progress.start (j : Session c) : Progress j [] c.entry :=
  ⟨c.entry.mem,.start,(by intro e he;cases he),KeepsBorrowed.refl _ _,.refl _ _ _,rfl⟩

theorem Progress.append (h : Progress j es s) (p : c.Path s fs u)
    (stable : Unchanged c.req c.frame (view s) (view u)) : Progress j (es ++ fs) u := by
  obtain ⟨m,b⟩ := h
  obtain ⟨out,path,eq⟩ := p.scheduled j.env j.rights j.held es.length m b.held
  exact ⟨out,.localPath b.path path,b.allowed.append (p.borrowed_accesses j.rights),eq,
    b.frame.trans stable,p.keeps_platform.trans b.platform⟩

theorem Reached.loaded (h : Reached j es u m) : Loaded j u :=
  fun p hp => h.frame p (fun x => j.separate p (.inl x) (.inr (.inl hp)))
    (fun x => j.separate p (.inr x) (.inr (.inl hp)))

theorem Reached.actual (h : Reached j es u m) : Loaded j {u with mem := m} :=
  h.held.loaded h.frame

theorem Reached.next (h : Reached j es u m) (path : History j (es ++ fs) t)
    (ok : Allowed j fs) (plat : abiPlatform t = abiPlatform u)
    (stable : Preserved c.req c.frame (view u) (view (overlay j u t))) :
    Progress j (es ++ fs) (overlay j u t) :=
  ⟨t.mem,path,h.allowed.append ok,overlay_held j u t,h.frame.trans stable.frame,plat.trans h.platform⟩

theorem RegionMap.of_shared (sh : ∀ p, b.shared p → j.area.protected p)
    (write : ∀ p, b.exclusive p → c.auth.writable p) : RegionMap j b := by
  have own (p) (hp : b.exclusive p) := j.rights.write p (write p hp)
  exact ⟨fun p hp => hp.elim (sh p) (fun x => .inr (own p x)),own⟩

end Crypto.Kzg.ProofImpl.X86_64
