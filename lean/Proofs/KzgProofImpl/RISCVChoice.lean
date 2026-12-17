import Proofs.KzgProofImpl.RISCVProbePath

set_option autoImplicit false
namespace Crypto.Kzg.ProofImpl.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)


open EthLib.Cryptography.Kzg (computeQuotientEvalWithinDomain)
variable {c d : Context} {s t u v : CPU} {i : Nat} {es fs : List (List Access)}
  {x y z w a b x' y' : Fr} {poly poly' ws xs xs' vs : List Fr}

/-- Keep the executed prefix so a nested call continues at the caller's
actual schedule position, including intervening local instructions. -/
structure Loop where
  safe : Bool → Context → List (List Access) → CPU → Prop
  bound : Nat
  keep : ∀ {side c hist s es t}, safe side c hist s → Context.Path c s es t →
    Unchanged c.req c.frame (view s) (view t) → safe side c (hist ++ es) t

variable {side : Bool} {L : Loop} {hist : List (List Access)} {flag : Bool}

structure Wrote (L : Loop) (side : Bool) (hist : List (List Access)) (c : Context) (s t : CPU) (i : Nat) (x : Fr) (es : List (List Access)) : Prop where
  safe : L.safe side c (hist ++ es) t
  effect : Store c.req (slot c.req.quotient i) (view s) (view t) x
  after : AtIndex c t i (tickAt true)

def Handles (L : Loop) (c d : Context) :=
  ∀ {hist : List (List Access)} {s t : CPU} {i : Nat} {w y y' : Fr} {poly poly' : List Fr},
    L.safe false c hist s → L.safe true d hist t →
    AtIndex c s i (scanChoice true) → AtIndex d t i (scanChoice true) →
    s.reg 24#5 = BitVec.ofNat 64 (32 * i) → t.reg 24#5 = BitVec.ofNat 64 (32 * i) → i < 4096 →
    (c.req.hit i).Canonical (view s) → (d.req.hit i).Canonical (view t) →
    residue (view s) (slot c.req.roots i).base = FrInverse.encodeValue w →
    residue (view t) (slot d.req.roots i).base = FrInverse.encodeValue w →
    (c.req.hit i).answer (view s) = FrInverse.encodeValue (computeQuotientEvalWithinDomain w poly.toArray y) →
    (d.req.hit i).answer (view t) = FrInverse.encodeValue (computeQuotientEvalWithinDomain w poly'.toArray y') →
    ∃ u v es, Wrote L false hist c s u i (computeQuotientEvalWithinDomain w poly.toArray y) es ∧
      Wrote L true hist d t v i (computeQuotientEvalWithinDomain w poly'.toArray y') es ∧ es.length ≤ L.bound

theorem Inspected.scale (p : Inspected c s t i false es) : Before c t i .scale :=
  ⟨p.after.running,p.after.pc,⟨p.after.running.regs,p.after.indexEq,fun _ => p.extra⟩⟩

theorem Step.wrote (p : Step c s t i .scale x a es) (hi : i < 4096) (ok : L.safe side c hist s) :
    Wrote L side hist c s t i (x*a) es := by
  have l := p.running.active.ready.layout
  exact ⟨L.keep ok p.path (Preserved.field l hi .scale p.effect).frame,
    Store.field l p.effect,⟨p.running,p.pc,p.indexEq⟩⟩

def writeCost (L : Loop) := 30 + (L.bound + (10 + fieldCost .scale))

theorem Inspected.attach (p : Inspected c s t i flag es)
    (q : Wrote L side (hist ++ es) c t u i x fs) : Wrote L side hist c s u i x (es ++ fs) := by
  have h := q.effect
  rw [p.stable] at h
  exact ⟨by simpa only [List.append_assoc] using q.safe,h,q.after⟩

theorem Inspected.keep (p : Inspected c s t i flag es) (ok : L.safe side c hist s) : L.safe side c (hist ++ es) t :=
  L.keep ok p.path (by rw [p.stable];exact Unchanged.refl _ _ _)

theorem write_pair (handles : Handles L c d) (same : Public c d)
    (a₀ : L.safe false c hist s) (b₀ : L.safe true d hist t)
    (h : AtIndex c s i scanAt) (g : AtIndex d t i scanAt)
    (l : Entries c.req z y poly (view s) i (w::ws) (x::xs) (a::vs))
    (r : Entries d.req z y' poly' (view t) i (w::ws) (x'::xs') (a::vs)) :
    ∃ u v es, Wrote L false hist c s u i (choose z y poly (w,x,a)) es ∧
      Wrote L true hist d t v i (choose z y' poly' (w,x',a)) es ∧ es.length ≤ writeCost L := by
  obtain ⟨s',t',flag,e,p,q,n⟩ := inspect_pair h g same l.index (l.test.trans r.test.symm)
  have l' : Entries c.req z y poly (view s') i (w::ws) (x::xs) (a::vs) := p.stable.symm ▸ l
  have r' : Entries d.req z y' poly' (view t') i (w::ws) (x'::xs') (a::vs) := q.stable.symm ▸ r
  have test := p.test.trans l.test
  cases flag with
  | true =>
    obtain ⟨u,v,f,j,k,m⟩ := handles (w := w) (poly := poly) (poly' := poly') (y := y) (y' := y')
      (p.keep a₀) (q.keep b₀) p.after q.after p.extra q.extra l.index
      l'.hit.1 r'.hit.1 l'.roots.head r'.roots.head l'.hit.2 r'.hit.2
    have hit := test.mp rfl
    simp only [choose,hit,if_true]
    exact ⟨u,v,e ++ f,p.attach j,q.attach k,by rw [List.length_append,writeCost];omega⟩
  | false =>
    obtain ⟨u,v,f,j,k,m⟩ := step_pair p.scale q.scale same l.index (l'.scale _) (r'.scale _)
    have miss : ¬(w-z).isZero = true := fun h => Bool.false_ne_true (test.mpr h)
    simp only [choose,if_neg miss]
    exact ⟨u,v,e ++ f,p.attach (j.wrote l.index (p.keep a₀)),q.attach (k.wrote r.index (q.keep b₀)),
      by rw [List.length_append,writeCost];omega⟩

end Crypto.Kzg.ProofImpl.RISCV64
