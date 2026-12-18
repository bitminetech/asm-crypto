import Proofs.BlsMiller.X86Resources
import Proofs.BlsG2Add.X86Equal

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 1900000
namespace Crypto.BlsMiller.X86_64

open Crypto.BlsFp6Mul.X86_64 (Subset permits_weaken field_weaken)
open Crypto.X86_64 (Environment Event)
open Crypto.BlsG2Double.X86_64 (weaken_replay weaken_schedule)
open X86 Crypto.Baseline
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (CodeAuthority)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsFp6Mul.X86_64 (byte_from_cells)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG2Add.X86_64 (CanRead CanWrite linkRegion)

variable [FeatureProfile]

structure Raw (k : Bool) (s : Cpu) (a : Authority) (l : Layout) (own : Nat) : Prop where
  bounds : Bounds k s l own
  code : ∀ i : Image k, loaded (i.bytes s) (i.addr s) s
  executeCode : ∀ (i : Image k) (n : Nat), n < byteLength (i.bytes s) →
    X86.canonical (i.addr s + BitVec.ofNat 64 n) = true ∧ a.executable (i.addr s + BitVec.ofNat 64 n)
  memory : ByteGrants l own a
  readArithmetic : ∀ op, CanRead (arithmeticPool k s op) a
  arithmetic : ∀ op, readWords (byteView s.mem) (arithmeticPool k s op).base = modulusWords
  inverse : s.mem.readSize .q ((arithmeticPool k s .multiply).base + 48#64) =
    BitVec.ofNat 64 BlsFpMul.negInverse
  readNeg : CanRead (negPool k s) a
  neg : readWords (byteView s.mem) (negPool k s).base = modulusWords
  one : k = true → BlsMillerAdd.Constant l own (byteView s.mem) (oneRegion s).base
  readOne : k = true → CanRead (oneRegion s) a

def clip (k : Bool) (s : Cpu) (a : Authority) (l : Layout) (own : Nat) : Authority :=
  ⟨fun p => a.readable p ∧ (scopeAt k s l own).protected p,
   fun p => a.writable p ∧ owned l own p,
   fun p => a.executable p ∧ ∃ i : Image k, (extent s i).Contains p⟩

variable {k : Bool} {s curr out : Cpu} {l : Layout} {own : Nat} {a b : Authority}
  {sc : BorrowScope} {env : Environment sc} {es : List Event} {tick : Nat}

theorem clip_scoped : ScopedAuthority (scopeAt k s l own) (clip k s a l own) :=
  ⟨fun _ h => h.2,fun _ h => h.2,fun _ h => .inl (.inl h.2)⟩

theorem clip_subset : Subset (clip k s a l own) a :=
  ⟨fun _ h => h.1,fun _ h => h.1,fun _ h => h.1⟩

theorem Raw.context (r : Raw k s a l own) : Context k s (clip k s a l own) l own s := by
  refine ⟨r.bounds,r.code,?_,⟨r.memory.space,?_,?_⟩,?_,r.arithmetic,r.inverse,?_,r.neg,r.one,?_⟩
  · intro i
    constructor
    · intro j fit
      have ex := r.executeCode i j fit
      exact ⟨ex.1,ex.2,i,caller_region_contains_offset _ (r.bounds.codeValid i) j fit⟩
    · intro p ex wr
      obtain ⟨id,h⟩ := ex.2
      exact r.bounds.codeFixed id p wr.2 h
  · intro p h
    have grant := r.memory.reads p h
    refine ⟨grant.1,grant.2,?_⟩
    rcases h with input | state | stack
    · exact .inl (.inr (.inr (.inr (.inr (.inr input)))))
    · exact .inr (.inl state)
    · exact .inr (.inr (.inr stack))
  · intro p h
    have grant := r.memory.writes p h
    exact ⟨grant.1,grant.2,h⟩
  · intro op p h
    have grant := r.readArithmetic op p h
    exact ⟨grant.1,grant.2,.inl (.inr (.inl ⟨op,h⟩))⟩
  · intro p h
    have grant := r.readNeg p h
    exact ⟨grant.1,grant.2,.inl (.inr (.inr (.inl h)))⟩
  · intro eq p h
    have grant := r.readOne eq p h
    exact ⟨grant.1,grant.2,.inl (.inr (.inr (.inr (.inl ⟨eq,h⟩))))⟩

theorem clip_link (r : CanRead (linkRegion s) a) :
    CanRead (linkRegion s) (clip k s a l own) := by
  intro p h
  exact ⟨(r p h).1,(r p h).2,.inl (.inr (.inr (.inr (.inr (.inl h)))))⟩

omit [FeatureProfile] in
private theorem neg_weaken (h : Subset a b)
    (q : BlsFp2NegStandard.X86_64.Path s a curr es out) :
    BlsFp2NegStandard.X86_64.Path s b curr es out := by
  induction q with
  | nil => exact .nil _
  | segment i f _ ih => exact .segment i (field_weaken h f) ih
  | call hi live fetch pc target grant _ ih =>
    exact .call hi live fetch pc target (permits_weaken h grant) ih

omit [FeatureProfile] in
private theorem field_schedule {dec bs addr} (h : Subset a b)
    (r : Crypto.X86_64.FieldReplay.ScheduledExecution dec bs addr a env tick curr es out) :
    Crypto.X86_64.FieldReplay.ScheduledExecution dec bs addr b env tick curr es out := by
  induction r with
  | nil => exact .nil _ _
  | step live fetch form obs grant _ ih => exact .step live fetch form obs (permits_weaken h grant) ih

omit [FeatureProfile] in
private theorem neg_schedule (h : Subset a b)
    (q : BlsFp2NegStandard.X86_64.ScheduledPath s a env tick curr es out) :
    BlsFp2NegStandard.X86_64.ScheduledPath s b env tick curr es out := by
  induction q with
  | nil => exact .nil _ _
  | segment i f _ ih => exact .segment i (field_schedule h f) ih
  | call hi live fetch pc target grant _ ih =>
    exact .call hi live fetch pc target (permits_weaken h grant) ih

theorem Path.weaken (h : Subset a b) (p : Path k s a curr es out) : Path k s b curr es out := by
  induction p with
  | nil => exact .nil _
  | piece r f _ ih => exact .piece r (weaken_replay h f) ih
  | neg f _ ih => exact .neg (neg_weaken h f) ih
  | sum add f _ ih => exact .sum add (f.weaken h) ih

theorem ScheduledPath.weaken (h : Subset a b) (p : ScheduledPath k s a env tick curr es out) :
    ScheduledPath k s b env tick curr es out := by
  induction p with
  | nil => exact .nil _ _
  | piece r f _ ih => exact .piece r (weaken_schedule h f) ih
  | neg f _ ih => exact .neg (neg_schedule h f) ih
  | sum add f _ ih => exact .sum add (f.weaken h) ih

#print axioms clip_scoped
#print axioms clip_subset
#print axioms Raw.context
#print axioms clip_link
#print axioms Path.weaken
#print axioms ScheduledPath.weaken

end Crypto.BlsMiller.X86_64
