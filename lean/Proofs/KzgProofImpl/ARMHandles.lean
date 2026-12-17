import Proofs.KzgProofImpl.ARMUnmask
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
open EthLib.Cryptography.Kzg (computeQuotientEvalWithinDomain)

variable {es fs : List InstructionObservation}

/-- The installed code can depend only on placement, the immutable image and the current
pointer arguments. The writable memory, caller-saved registers and prior outputs are arbitrary. -/
structure HitImage (c : Context) (s : State) : Prop where
  stable : Unchanged c.req c.frame (view c.entry) (view s)
  installed : ∀ u : State, ∀ i < 4096,
    u.pc = Edge.receiver c.base .hit → u.sp = c.frame.low →
    QuotientInDomain.ARM64.request u = c.req.hit i →
    Unchanged c.req c.frame (view s) (view u) →
    (∀ p, u.mem.perm p = s.mem.perm p) → QuotientInDomain.ARM64.Installed (hitCtx u)

theorem HitImage.keep (h : HitImage c s) (path : c.Path s es t)
    (same : Unchanged c.req c.frame (view s) (view t)) : HitImage c t :=
  ⟨h.stable.trans same,fun u i hi pc sp req still perm => h.installed u i hi pc sp req (same.trans still)
    (fun p => (perm p).trans (path.keeps_permissions p))⟩

def nativeLoop (origin : Context) : Loop where
  path := Context.Path
  safe := HitImage
  bound := 21 + QuotientInDomain.ARM64.instructionBound ⟨origin.entry⟩ + 1
  localPath p := p
  append p q := p.append q
  keep h p e := h.keep p e

theorem Transit.hit_admission (a : Transit c .hit s u es)
    (idx : AtIndex c s i (scanChoice true)) (off : s.readReg64 .x27 = (slot c.req.quotient i).base)
    (hi : i < 4096) (valid : (c.req.hit i).Canonical (view s)) (im : HitImage c s) :
    QuotientInDomain.ARM64.Resources (hitCtx u) :=
  a.hit_resources idx off hi valid (im.installed u i hi a.push.pc a.push.stack (a.hit_request idx off)
    a.keep.frame a.path.keeps_permissions)

theorem Transit.hit_done (a : Transit c .hit s u es)
    (idx : AtIndex c s i (scanChoice true)) (off : s.readReg64 .x27 = (slot c.req.quotient i).base)
    (hi : i < 4096) (valid : (c.req.hit i).Canonical (view s)) (im : HitImage c s)
    (answer : (c.req.hit i).answer (view s) = FrInverse.encodeValue x)
    (path : (hitCtx u).Path (hitCtx u).entry fs v)
    (res : QuotientInDomain.ARM64.Result (hitCtx u).entry v) :
    ∃ t, c.Path s (es ++ fs) t ∧ HitImage c t ∧ AfterHit c t i ∧
      Store c.req (slot c.req.quotient i) (view s) (view t) x := by
  obtain ⟨t,p,r,frame⟩ := a.unmask_hit idx off hi path res
  have l := a.push.active.ready.layout
  have stable := frame.keep l (fun _ x => l.hit_writable hi x)
  have next := a.push.active.step p stable
  exact ⟨t,a.path.append p,im.keep (a.path.append p) (a.keep.trans stable).frame,
    a.wrote_hit idx off hi valid answer frame r next⟩

theorem hit_bound (a b : QuotientInDomain.ARM64.Context) :
    QuotientInDomain.ARM64.instructionBound a = QuotientInDomain.ARM64.instructionBound b := by
  simp only [QuotientInDomain.ARM64.instructionBound, QuotientInDomain.ARM64.suffixCost,
    QuotientInDomain.ARM64.loopsCost, QuotientInDomain.ARM64.batchCost,
    BatchInverse.ARM64.instructionBound,QuotientInDomain.batchCall]

theorem handle_hit (same : Public c d) : Handles (nativeLoop c) c d := by
  intro s t i w y y' poly poly' im jm h g off off' hi a b f g₀ x y₀
  obtain ⟨u,v,e,p,q,n⟩ := transit_pair (k := .hit) h.running g.running same
    (by intro h;cases h) (by intro h;cases h) trivial trivial h.pc g.pc
  have point : (hitCtx u).point = (hitCtx v).point := by
    rw [p.hit_point h off hi,q.hit_point g off' hi,QuotientInDomain.Request.atZ,QuotientInDomain.Request.atZ]
    exact congrArg FrInverse.decodeValue (f.trans g₀.symm)
  have lr : (hitCtx u).entry.readReg64 .lr = (hitCtx v).entry.readReg64 .lr := by
    change u.readReg64 .lr = v.readReg64 .lr
    rw [p.push.ret,q.push.ret,same.base]
  obtain ⟨_,_,j,r,z,m,ra,rb⟩ := QuotientInDomain.ARM64.local_pair (p.hit_public q same h off hi g off')
    (p.hit_admission h off hi a im) (q.hit_admission g off' hi b jm) lr point
  obtain ⟨l,left,la,lb,lc⟩ := p.hit_done h off hi a im x r ra
  obtain ⟨k,right,ka,kb,kc⟩ := q.hit_done g off' hi b jm y₀ z rb
  obtain ⟨eq,cost⟩ := skip_public lb kb same
  obtain ⟨lp,ls,lm⟩ := lb.next
  obtain ⟨kp,ks,km⟩ := kb.next
  refine ⟨skipped l,skipped k,(e ++ j) ++ skipEvents l,
    ⟨left.append lp,la.keep lp ?_,by rw [lm];exact lc,ls⟩,
    ⟨?_,ka.keep kp ?_,by rw [km];exact kc,ks⟩,?_⟩
  · rw [lm];exact Unchanged.refl _ _ _
  · rw [eq];exact right.append kp
  · rw [km];exact Unchanged.refl _ _ _
  · rw [List.length_append,List.length_append]
    rw [hit_bound _ ⟨c.entry⟩] at m
    exact Nat.add_le_add (Nat.add_le_add n m) cost

#print axioms handle_hit

end Crypto.Kzg.ProofImpl.ARM64
