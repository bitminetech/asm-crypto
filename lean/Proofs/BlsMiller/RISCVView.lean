import Proofs.BlsMiller.RISCVResources
import Proofs.BlsFp6Mul.RISCVViewReplay
import Proofs.BlsMiller.Original

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 2400000
namespace Crypto.BlsMiller.RISCV64

open Crypto.BlsFpNeg (modulusWords)
open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem restrictMem restricted_scope restricted_read
  restricted_write restricted_read8 restricted_read64 restricted_exec restore_replay)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)

private theorem window {r : Region} (valid : r.Valid) {off : Nat}
    (fits : off + 8 ≤ r.bytes) {i : Nat} (hi : i < 8) :
    r.Contains (r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ valid _ (by omega)

private theorem restrictRead {scope : BorrowScope} {mem : Crypto.RISCV64.Memory} {r : Region}
    (valid : r.Valid) (grant : ReadWindow r mem) (held : ∀ p, r.Contains p → scope.protected p) :
    ReadWindow r (restrictMem scope mem) := by
  intro off alignment fits
  simp only [Access.permitted, Crypto.RISCV64.Width.bytes]
  rw [restricted_read (n := 8) (fun i hi => held _ (window valid fits hi))]
  exact grant off alignment fits

structure Resources (k : Bool) (s : CPU) (l : Layout) (own : Nat) : Prop where
  bounds : Bounds k s l own
  placed : Placed k s s
  memory : MemoryGrants l own s.mem
  readArithmetic : ∀ op, ReadWindow (arithmeticPool k s op) s.mem
  arithmetic : ∀ op, readWords s.mem (arithmeticPool k s op).base = modulusWords
  inverse : s.mem.read64 ((arithmeticPool k s .multiply).base + 48#64) =
    BitVec.ofNat 64 BlsFpMul.negInverse
  readNeg : ReadWindow (negPool k s) s.mem
  neg : readWords s.mem (negPool k s).base = modulusWords
  one : k = true → BlsMillerAdd.Constant l own s.mem (oneRegion s).base
  readOne : k = true → ReadWindow (oneRegion s) s.mem


variable {k : Bool} {s : CPU} {l : Layout} {own : Nat}

noncomputable def clipped (k : Bool) (s : CPU) (l : Layout) (own : Nat) :=
  view (scopeAt k s l own) s

theorem Resources.clip (c : Resources k s l own) :
    Context k (clipped k s l own) l own (clipped k s l own) := by
  let scope := scopeAt k s l own
  let v := view scope s
  have b := c.bounds
  have mem : MemoryGrants l own v.mem := by
    refine ⟨c.memory.space,?_,?_⟩
    · intro p hit
      have held : scope.protected p := by
        rcases hit with ext | state | stack
        · exact .inl (.inr (.inr (.inr (.inr ext))))
        · exact .inr (.inl state)
        · exact .inr (.inr (.inr stack))
      rw [show v.mem = restrictMem scope s.mem from view_mem _ _, restricted_read (n := 1)]
      · exact c.memory.reads p hit
      · intro i hi
        have : i = 0 := by omega
        subst i
        simpa using held
    · intro p hit
      rw [show v.mem = restrictMem scope s.mem from view_mem _ _, restricted_write (n := 1)]
      · exact c.memory.writes p hit
      · intro i hi
        have : i = 0 := by omega
        subst i
        simpa using hit
  refine ⟨?_,?_,restricted_scope scope s.mem,mem,?_,?_,?_,?_,?_,?_,?_⟩
  · exact ⟨b.space,b.aligned,b.kind,b.room,b.codeValid,b.codeFixed,b.arithmeticValid,
      b.arithmeticFixed,b.negValid,b.negFixed⟩
  · refine ⟨?_,?_,c.placed.even⟩
    · intro id i fit
      change UInt8.ofBitVec (v.mem.read8 (id.addr s + BitVec.ofNat 64 i)) = _
      rw [view_mem, restricted_read8]
      exact c.placed.image id i fit
    · intro id
      change v.mem.canExec (extent s id).base (byteLength id.bytes + 2) = true
      rw [view_mem, restricted_exec (n := byteLength id.bytes + 2) (scope := scope)
        (m := s.mem) (fun i hi => .inl (.inl ⟨id,caller_region_contains_offset _ (b.codeValid id) i hi⟩))]
      exact c.placed.exec id
  · intro op
    exact restrictRead (scope := scope) (b.arithmeticValid op) (c.readArithmetic op)
      (fun _ h => .inl (.inr (.inl ⟨op,h⟩)))
  · intro op
    change readWords v.mem (arithmeticPool k s op).base = _
    simp only [v,view_mem,readWords,restricted_read64]
    exact c.arithmetic op
  · change v.mem.read64 ((arithmeticPool k s .multiply).base + 48#64) = _
    rw [view_mem,restricted_read64]
    exact c.inverse
  · exact restrictRead (scope := scope) b.negValid c.readNeg (fun _ h => .inl (.inr (.inr (.inl h))))
  · change readWords v.mem (negPool k s).base = _
    simp only [v,view_mem,readWords,restricted_read64]
    exact c.neg
  · intro add
    have one := c.one add
    refine ⟨one.valid,one.fixed,?_⟩
    change (readWords v.mem (oneRegion s).base).value = _
    simp only [v,view_mem,readWords,restricted_read64]
    exact one.value
  · intro add
    exact restrictRead (scope := scope) (r := oneRegion s) (c.one add).valid (c.readOne add)
      (fun _ h => .inl (.inr (.inr (.inr (.inl ⟨add,h⟩)))))

theorem clipped_original (k : Bool) (s : CPU) (l : Layout) (own : Nat) :
    Original l s.mem (clipped k s l own).mem := by
  constructor <;> simp only [clipped,view_mem,BlsG2Double.readPoint,readQ,readFp2,readWords,restricted_read64,implies_true]

theorem view_value (scope : BorrowScope) (s : CPU) (p : Addr) :
    BlsG2Double.pointValue (view scope s).mem p = BlsG2Double.pointValue s.mem p := by
  simp only [BlsG2Double.pointValue,readFp2,readWords,view_mem,restricted_read64]

theorem Path.rebase {start anchor curr out : CPU} {events : List (List Access)}
    (path : Path k start curr events out) (same : ∀ id : Image k, id.addr start = id.addr anchor) :
    Path k anchor curr events out := by
  induction path with
  | nil => exact .nil _
  | segment id head _ ih =>
    rw [same id] at head
    exact .segment id head ih

theorem Path.restore {scope : BorrowScope} {start curr out actual : CPU}
    {events : List (List Access)} (path : Path k start curr events out)
    (eq : curr = view scope actual) :
    ∃ final, Path k start actual events final ∧ out = view scope final ∧
      ∀ p, ¬scope.exclusive p → final.mem.cells p = actual.mem.cells p := by
  induction path generalizing actual with
  | nil => exact ⟨actual, .nil _, eq, fun _ _ => rfl⟩
  | segment id head _ ih =>
    obtain ⟨mid, before, eq, unchanged⟩ := restore_replay head actual eq
    obtain ⟨final, after, relation, frame⟩ := ih eq
    exact ⟨final, .segment id before after, relation, fun p away => (frame p away).trans (unchanged p away)⟩

#print axioms Resources.clip
#print axioms clipped_original
#print axioms view_value
#print axioms Path.rebase
#print axioms Path.restore

end Crypto.BlsMiller.RISCV64
