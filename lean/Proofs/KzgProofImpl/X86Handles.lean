import Proofs.KzgProofImpl.X86Post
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

def Paired (j : Session c) (k : Session d) (side : Bool) (a : Context) (hist : List Event) (u : Cpu) :=
  ∀ l : Session a, (if side then (⟨d,k⟩ : Σ v, Session v) else ⟨c,j⟩) = ⟨a,l⟩ →
    Progress l hist u

abbrev hitMeter (c : Context) := QuotientInDomain.X86_64.instructionBound ⟨c.entry,c.adx,c.auth⟩

def nativeLoop (j : Session c) (k : Session d) : Loop where
  safe := Paired j k
  bound := 21 + hitMeter c + 1
  keep h p e l eq := (h l eq).append p e

theorem Progress.left (r : Progress j es u) (k : Session d) :
    (nativeLoop j k).safe false c es u := by
  intro l h
  change (⟨c,j⟩ : Σ v, Session v) = ⟨c,l⟩ at h
  have e := eq_of_heq (Sigma.mk.inj h).2
  subst l; exact r

theorem Progress.right (r : Progress k' es u) (j : Session c) :
    (nativeLoop j k').safe true d es u := by
  intro l h
  change (⟨d,k'⟩ : Σ v, Session v) = ⟨d,l⟩ at h
  have e := eq_of_heq (Sigma.mk.inj h).2
  subst l; exact r

theorem hit_bound (c : Context) (u : Cpu) :
    QuotientInDomain.X86_64.instructionBound (hitCtx c u) = hitMeter c := by
  simp only [hitMeter,QuotientInDomain.X86_64.instructionBound,QuotientInDomain.X86_64.suffixCost,
    QuotientInDomain.X86_64.loopsCost,QuotientInDomain.X86_64.batchCost,
    BatchInverse.X86_64.instructionBound,QuotientInDomain.batchCall]
  rfl

theorem handle_hit (same : Public c d) (im : ImageFacts j) (jm : ImageFacts k') :
    Handles (nativeLoop j k') c d := by
  intro hist s t i w y y' poly poly' pa pb h g off off' hi a b f g₀ x y₀
  obtain ⟨u,v,e,p,q,n⟩ := transit_pair (k := .hit) h.running g.running same
    (by intro h;cases h) (by intro h;cases h) (im.target _) (jm.target _) h.pc g.pc
  obtain ⟨m,ha⟩ := (pa j rfl).append p.path p.keep.frame
  obtain ⟨o,hb⟩ := (pb k' rfl).append q.path q.keep.frame
  obtain ⟨l,la,lp,lv⟩ := p.hit_enter h hi a im ha
  obtain ⟨r,ra,rp,rv⟩ := q.hit_enter g hi b jm hb
  have point : (hitCtx c {u with mem := m}).point = (hitCtx d {v with mem := o}).point := by
    rw [lp,rp,p.hit_point h off hi,q.hit_point g off' hi,QuotientInDomain.Request.atZ,QuotientInDomain.Request.atZ]
    exact congrArg FrInverse.decodeValue (f.trans g₀.symm)
  have pub := p.hit_public q same h off hi g off'
  obtain ⟨left,right,steps,bound,lr,rr,le,re,lc,rc⟩ := l.joined r
    (la.shift (hist ++ e).length) (ra.shift (hist ++ e).length) ⟨pub.base,pub.stack,pub.req,pub.adx⟩ point
  obtain ⟨ph,fh,lh,ah⟩ := p.hit_progress h hi ha la lv lr le lc
  obtain ⟨pg,fg,lg,ag⟩ := q.hit_progress g hi hb ra rv rr re rc
  obtain ⟨lh,st⟩ := p.wrote_hit h off hi a x fh lh ah
  obtain ⟨lg,sr⟩ := q.wrote_hit g off' hi b y₀ fg lg ag
  obtain ⟨eq,cost⟩ := skip_public lh lg same
  obtain ⟨pl,sl,ml⟩ := lh.next
  obtain ⟨pr,sr',mr⟩ := lg.next
  have hl := ph.append pl (by rw [ml];exact Unchanged.refl _ _ _)
  have hr := pg.append pr (by rw [mr];exact Unchanged.refl _ _ _)
  refine ⟨_,_,(e ++ steps) ++ skipEvents (overlay j u left),
    ⟨?_,by rw [ml];exact st,sl⟩,⟨?_,by rw [mr];exact sr,sr'⟩,?_⟩
  · simpa only [List.append_assoc] using hl.left k'
  · rw [eq];simpa only [List.append_assoc] using hr.right j
  · rw [List.length_append,List.length_append]
    rw [hit_bound] at bound
    exact Nat.add_le_add (Nat.add_le_add n bound) cost

#print axioms handle_hit

end Crypto.Kzg.ProofImpl.X86_64
