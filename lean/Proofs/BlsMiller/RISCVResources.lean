import Proofs.BlsMiller.RISCVTables
import Proofs.BlsMillerAdd.Constant

set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 3600000

namespace Crypto.BlsMiller.RISCV64

open Crypto.RISCV64 (CPU Addr Access Memory)
open Crypto.Baseline (Region BorrowScope)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read caller_region_write)

def scopeAt (k : Bool) (s : CPU) (l : Layout) (own : Nat) : BorrowScope where
  shared p := (∃ i : Image k, (extent s i).Contains p) ∨
    (∃ op, (arithmeticPool k s op).Contains p) ∨ (negPool k s).Contains p ∨
    (k = true ∧ (oneRegion s).Contains p) ∨ externalInput l p
  exclusive := owned l own

structure Bounds (k : Bool) (s : CPU) (l : Layout) (own : Nat) : Prop where
  space : Space l own
  aligned : Aligned l
  kind : l.addition = k
  room : 384 ≤ l.spill.bytes
  codeValid : ∀ i : Image k, (extent s i).Valid
  codeFixed : ∀ i : Image k, Fixed l own (extent s i)
  arithmeticValid : ∀ op, (arithmeticPool k s op).Valid
  arithmeticFixed : ∀ op, Fixed l own (arithmeticPool k s op)
  negValid : (negPool k s).Valid
  negFixed : Fixed l own (negPool k s)

structure Context (k : Bool) (s : CPU) (l : Layout) (own : Nat) (curr : CPU) : Prop where
  bounds : Bounds k s l own
  placed : Placed k s curr
  authority : ScopedPermissions (scopeAt k s l own) curr.mem
  memory : MemoryGrants l own curr.mem
  readArithmetic : ∀ op, ReadWindow (arithmeticPool k s op) curr.mem
  arithmetic : ∀ op, readWords curr.mem (arithmeticPool k s op).base = modulusWords
  inverse : curr.mem.read64 ((arithmeticPool k s .multiply).base + 48#64) =
    BitVec.ofNat 64 BlsFpMul.negInverse
  readNeg : ReadWindow (negPool k s) curr.mem
  neg : readWords curr.mem (negPool k s).base = modulusWords
  one : k = true → BlsMillerAdd.Constant l own curr.mem (oneRegion s).base
  readOne : k = true → ReadWindow (oneRegion s) curr.mem

variable {k : Bool} {s curr out : CPU} {events : List (List Access)} {l : Layout} {own : Nat}

theorem Bounds.holds (b : Bounds k s l own) : HoldsImage k s (scopeAt k s l own) :=
  ⟨fun i n h => .inl (.inl ⟨i, caller_region_contains_offset _ (b.codeValid i) n h⟩)⟩

theorem Path.grants (walk : Path k s curr events out) (g : MemoryGrants l own curr.mem) :
    MemoryGrants l own out.mem := by
  refine ⟨g.space,?_,?_⟩
  · intro p hit
    have h := walk.permission (.read p .byte) (by simp [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one,g.reads p hit])
    simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using h
  · intro p hit
    have h := walk.permission (.write p .byte) (by simp [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one,g.writes p hit])
    simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using h

theorem Context.advance (c : Context k s l own curr) (walk : Path k s curr events out) :
    Context k s l own out := by
  obtain ⟨scope,same⟩ := walk.frame c.authority
  have first (r : Region) (v : r.Valid) (w : 48 ≤ r.bytes) (f : Fixed l own r) :
      readWords out.mem r.base = readWords curr.mem r.base := by
    have valid : (BlsFp2Mul.fieldRegion r.base).Valid := by
      change r.base.toNat + r.bytes ≤ 2^64 at v
      change r.base.toNat + 48 ≤ 2^64
      omega
    apply BlsFp2Mul.read_field_agree _ valid
    intro p h
    change r.base.toNat ≤ p.toNat ∧ p.toNat < r.base.toNat + 48 at h
    exact same p (fun hit => f p hit ⟨h.1,by omega⟩)
  refine ⟨c.bounds,walk.keeps_placed c.placed,scope,walk.grants c.memory,
    fun op i a h => walk.permission _ (c.readArithmetic op i a h),?_,?_,
    fun i a h => walk.permission _ (c.readNeg i a h),?_,fun e => (c.one e).preserve same,
    fun e i a h => walk.permission _ (c.readOne e i a h)⟩
  · intro op
    exact (first _ (c.bounds.arithmeticValid op) (by cases op <;> first | exact Nat.le_refl 48 | exact (by decide : 48 ≤ 56))
      (c.bounds.arithmeticFixed op)).trans (c.arithmetic op)
  · rw [← c.inverse]
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro j
    apply same
    intro hit
    apply c.bounds.arithmeticFixed .multiply _ hit
    rw [BitVec.add_assoc]
    change (arithmeticPool k s .multiply).Contains
      ((arithmeticPool k s .multiply).base + (BitVec.ofNat 64 48 + BitVec.ofNat 64 j.val))
    rw [← BitVec.ofNat_add]
    exact caller_region_contains_offset _ (c.bounds.arithmeticValid .multiply) _
      (by change 48 + j.val < 56; omega)
  · exact (first _ c.bounds.negValid (by exact Nat.le_refl 48) c.bounds.negFixed).trans c.neg

private theorem align_offset {r : Region} {n : Nat} (a : r.base.toNat % 8 = 0) (off : n % 8 = 0) :
    (r.base + BitVec.ofNat 64 n).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),
    Nat.add_mod, a, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),off]

theorem read_window {m : Memory} {r : Region} (v : r.Valid) (a : r.base.toNat % 8 = 0)
    (g : Allows (fun p => m.canRead p 1 = true) r) : ReadWindow r m := by
  intro off aligned fit
  simp only [Access.permitted,Crypto.RISCV64.Width.bytes,Bool.and_eq_true,beq_iff_eq]
  exact ⟨align_offset a aligned,caller_region_read _ _ v g _ _ fit⟩

theorem write_window {m : Memory} {r : Region} (v : r.Valid) (a : r.base.toNat % 8 = 0)
    (g : Allows (fun p => m.canWrite p 1 = true) r) : WriteWindow r m := by
  intro off aligned fit
  simp only [Access.permitted,Crypto.RISCV64.Width.bytes,Bool.and_eq_true,beq_iff_eq]
  exact ⟨align_offset a aligned,caller_region_write _ _ v g _ _ fit⟩

#print axioms Bounds.holds
#print axioms Path.grants
#print axioms Context.advance
#print axioms read_window
#print axioms write_window

end Crypto.BlsMiller.RISCV64
