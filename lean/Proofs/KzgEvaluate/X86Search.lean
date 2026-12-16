import Proofs.KzgEvaluate.X86Rewind
import Proofs.KzgEvaluate.Scanning
namespace Crypto.Kzg.Evaluate.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (DataGrants step_add_operand)
open Crypto.X86_64 (DataByte)
variable {c d : Context} {s t u v : Cpu} {k : Site} {i : Nat} {op : Field} {x y : Fr}

open Crypto.Kzg.BatchInverse (scaled)
open Crypto.Kzg.BatchInverse.X86_64 (ReadWord)

open Crypto.Kzg.BatchInverse (Stored stored_transfer)

open Crypto.Kzg.QuotientInDomain (domain domain_length)
variable {es fs : List (Event)} {ws ps qs : List Fr} {w p q : Fr} {m n : Cpu}

abbrev WalkRoots (c : Context) (s : Cpu) (i : Nat) (ws ps : List Fr) :=
  Scanning c.req (view c.entry) (view s) i ws ps

structure Exhausted (c : Context) (s : Cpu) : Prop where
  seed : Seed c s
  miss : lookup c.point domain c.polynomial = none

def ScanResult (c : Context) (s : Cpu) (d : Context) (t : Cpu) :=
  (Resolved c s ∧ Resolved d t) ∨ (Exhausted c s ∧ Exhausted d t)

theorem Inspected.advance (h : Inspected c s u i false es) (sk : Skipped c u m i fs)
    (l : WalkRoots c s i (w::ws) (p::ps)) : WalkRoots c m (i+1) ws ps := by
  apply l.next (fun z => Bool.false_ne_true (h.test.mpr z)) h.after.running.active.ready.layout
  rw [← h.stable]
  exact sk.stable

theorem Inspected.hit (h : Inspected c s u i true es) (j : Selected c u m i fs)
    (l : WalkRoots c s i (w::ws) (p::ps)) :
    c.Path u (fs ++ shortEvents m) (shortExit m) ∧ Resolved c (shortExit m) := by
  obtain ⟨path,answer⟩ := j.exit (by rw [h.stable];exact l.found (h.test.mp rfl))
  exact ⟨j.path.append path,answer⟩

theorem Rewound.exhausted (h : Rewound c s t es) (a : WalkRoots c s 4096 ws ps) :
    Exhausted c t := by
  have l := h.after.running.active.ready.layout
  exact ⟨⟨h.after,fun x hx => (h.stable x (l.apart x (.inl hx))).trans (a.shared x hx),
    Generated.keep (r := c.req) a.generated l.valid (fun x hx =>
      h.stable x (l.apart x (.inr (.inl (l.valid.rootPart x hx))))),a.canonical⟩,a.done⟩

theorem walk_roots (h : AtIndex c s i scanAt) (g : AtIndex d t i scanAt) (same : Public c d)
    (point : c.point = d.point)
    (l : WalkRoots c s i (w::ws) ps) (r : WalkRoots d t i (w::ws) qs) :
    ∃ u v es, c.Path s es u ∧ d.Path t es v ∧ ScanResult c u d v ∧ es.length ≤ (ws.length+1)*64 := by
  induction ws generalizing w i s t ps qs with
  | nil =>
    obtain ⟨p,ps,rfl⟩ := l.head
    obtain ⟨q,qs,rfl⟩ := r.head
    have hi := l.search.index
    have eq : matchAt c.req (view s) i ↔ matchAt d.req (view t) i := by
      rw [l.search.test,r.search.test]
      exact iff_of_eq (congrArg (fun z => FrInverse.encodeValue w = FrInverse.encodeValue z) point)
    obtain ⟨_,_,b,e,u,v,count⟩ := inspect_pair h g same hi eq
    cases b with
    | true =>
      obtain ⟨m,n,f,j,k,nf⟩ := select_pair u.after v.after same hi
      obtain ⟨a,an⟩ := u.hit j l
      obtain ⟨b,bn⟩ := v.hit k r
      obtain ⟨pub,len⟩ := short_public j k same
      rw [← pub] at b
      refine ⟨_,_,_,u.path.append a,v.path.append b,.inl ⟨an,bn⟩,?_⟩
      simp only [List.length_append];omega
    | false =>
      obtain ⟨m,n,f,j,k,nf⟩ := skip_pair u.after v.after same hi
      have a := u.advance j l
      have b := v.advance k r
      have left := j.after
      have right := k.after
      have finalIndex : i+1 = 4096 := l.search.length
      have dest : scanDestination i = rewindAt := by rw [scanDestination,finalIndex];rfl
      rw [dest,finalIndex] at left right
      rw [finalIndex] at a b
      obtain ⟨_,_,z,one,two,nz⟩ := rewind_pair left right same
      refine ⟨_,_,_,(u.path.append j.path).append one.path,(v.path.append k.path).append two.path,
        .inr ⟨one.exhausted a,two.exhausted b⟩,?_⟩
      simp only [List.length_append];omega
  | cons w' ws ih =>
    obtain ⟨p,ps,rfl⟩ := l.head
    obtain ⟨q,qs,rfl⟩ := r.head
    have hi := l.search.index
    have eq : matchAt c.req (view s) i ↔ matchAt d.req (view t) i := by
      rw [l.search.test,r.search.test]
      exact iff_of_eq (congrArg (fun z => FrInverse.encodeValue w = FrInverse.encodeValue z) point)
    obtain ⟨_,_,b,e,u,v,count⟩ := inspect_pair h g same hi eq
    cases b with
    | true =>
      obtain ⟨m,n,f,j,k,nf⟩ := select_pair u.after v.after same hi
      obtain ⟨a,an⟩ := u.hit j l
      obtain ⟨b,bn⟩ := v.hit k r
      obtain ⟨pub,len⟩ := short_public j k same
      rw [← pub] at b
      refine ⟨_,_,_,u.path.append a,v.path.append b,.inl ⟨an,bn⟩,?_⟩
      simp only [List.length_append];omega
    | false =>
      obtain ⟨m,n,f,j,k,nf⟩ := skip_pair u.after v.after same hi
      have a := u.advance j l
      have b := v.advance k r
      have left := j.after
      have right := k.after
      have dest : scanDestination i = scanAt := if_pos a.search.index
      rw [dest] at left right
      obtain ⟨x,y,z,one,two,choice,nz⟩ := ih left right a b
      refine ⟨_,_,_,(u.path.append j.path).append one,(v.path.append k.path).append two,choice,?_⟩
      simp only [List.length_append,List.length_cons];omega

theorem search_pair (h : ScanSeed c s) (g : ScanSeed d t) (same : Public c d)
    (point : c.point = d.point) :
    ∃ u v es, c.Path s es u ∧ d.Path t es v ∧ ScanResult c u d v ∧ es.length ≤ 4096*64 := by
  have l := Scanning.start h.valid h.atStart.running.active.ready.layout.valid h.shared h.roots
  have r := Scanning.start g.valid g.atStart.running.active.ready.layout.valid g.shared g.roots
  have aux (roots : List Fr) (len : roots.length = 4096)
      (left : WalkRoots c s 0 roots c.polynomial) (right : WalkRoots d t 0 roots d.polynomial) :
      ∃ u v es, c.Path s es u ∧ d.Path t es v ∧ ScanResult c u d v ∧ es.length ≤ 4096*64 := by
    cases roots with
    | nil => simp at len
    | cons a rest =>
      rw [List.length_cons] at len
      rw [← len]
      exact walk_roots h.atStart g.atStart same point left right
  exact aux domain domain_length l r

#print axioms search_pair
end Crypto.Kzg.Evaluate.X86_64
