import Proofs.KzgProofImpl.RISCVPost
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
def Paired (j : Session c) (k : Session d) (side : Bool) (a : Context) (hist : Events) (u : CPU) :=
  ∀ l : Session a, (if side then (⟨d,k⟩ : Σ v, Session v) else ⟨c,j⟩) = ⟨a,l⟩ →
    Progress l hist u

abbrev hitMeter (c : Context) := QuotientInDomain.RISCV64.instructionBound ⟨c.entry⟩

def nativeLoop (j : Session c) (k : Session d) : Loop where
  safe := Paired j k
  bound := 21 + hitMeter c + 1
  keep h p _ l eq := (h l eq).append p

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

theorem hit_bound (c : Context) (u : CPU) :
    QuotientInDomain.RISCV64.instructionBound (hitCtx u) = hitMeter c := by
  simp only [hitMeter,QuotientInDomain.RISCV64.instructionBound,QuotientInDomain.RISCV64.suffixCost,
    QuotientInDomain.RISCV64.loopsCost,QuotientInDomain.RISCV64.batchCost,
    BatchInverse.RISCV64.instructionBound,QuotientInDomain.batchCall]

theorem handle_hit (same : Public c d) (im : ImageFacts j) (jm : ImageFacts k') :
    Handles (nativeLoop j k') c d := by
  intro hist s t i w y y' poly poly' pa pb h g off off' hi a b f g₀ x y₀
  obtain ⟨u,v,e,p,q,n⟩ := transit_pair (k := .hit) h.running g.running same
    (by intro h;cases h) (by intro h;cases h) trivial trivial h.pc g.pc
  obtain ⟨_,_,m,ha⟩ := (pa j rfl).append p.path
  obtain ⟨_,_,o,hb⟩ := (pb k' rfl).append q.path
  let l := p.hit_call h off hi ha im a
  let r := q.hit_call g off' hi hb jm b
  have point : (hitCtx {u with mem := m}).point = (hitCtx {v with mem := o}).point := by
    rw [p.hit_point_actual h off hi ha,q.hit_point_actual g off' hi hb,QuotientInDomain.Request.atZ,QuotientInDomain.Request.atZ]
    exact congrArg FrInverse.decodeValue (f.trans g₀.symm)
  have pub := p.hit_public q same h off hi g off'
  obtain ⟨left,right,steps,bound,lr,rr,le,re,lc,rc⟩ := hit_joined
    (hitEnv l (p.hit_map h off hi ha im) (hist ++ e).length)
    (hitEnv r (q.hit_map g off' hi hb jm) (hist ++ e).length)
    (by rw [same.base]) ⟨pub.base,pub.stack,pub.req⟩ point
  obtain ⟨w₁,ph,fh,lh,ah⟩ := p.hit_progress h off hi ha im a lr le lc
  obtain ⟨w₂,pg,fg,lg,ag⟩ := q.hit_progress g off' hi hb jm b rr re rc
  obtain ⟨lh,st⟩ := p.wrote_hit h off hi a x fh lh ah
  obtain ⟨lg,sr⟩ := q.wrote_hit g off' hi b y₀ fg lg ag
  obtain ⟨eq,cost⟩ := skip_public lh lg same
  obtain ⟨pl,sl,ml⟩ := lh.next
  obtain ⟨pr,sr',mr⟩ := lg.next
  have hl := ph.append pl
  have hr := pg.append pr
  refine ⟨_,_,(e ++ steps) ++ skipEvents w₁,
    ⟨?_,by rw [ml];exact st,sl⟩,⟨?_,by rw [mr];exact sr,sr'⟩,?_⟩
  · simpa only [List.append_assoc] using hl.left k'
  · rw [eq];simpa only [List.append_assoc] using hr.right j
  · rw [List.length_append,List.length_append]
    change steps.length ≤ QuotientInDomain.RISCV64.instructionBound (hitCtx {u with mem := m}) at bound
    rw [hit_bound] at bound
    exact Nat.add_le_add (Nat.add_le_add n bound) cost

#print axioms handle_hit


end Crypto.Kzg.ProofImpl.RISCV64
