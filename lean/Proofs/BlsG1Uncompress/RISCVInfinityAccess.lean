import Proofs.BlsG1Uncompress.RISCVHeaderAccess
import Proofs.BlsG1Uncompress.RISCVInfinityValues

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline (Region)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsFp12Conjugate.RISCV64 (runCopy copyLoop)
open Crypto.AES128CTR.RISCV64 (run_permitted_after)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

def outputField (s : CPU) (off : Nat) : Region := ⟨s.reg 11#5 + BitVec.ofNat 64 off, 48⟩

theorem output_field_address {s : CPU} (h : CallerMemory s) (off : Nat) (fits : off + 48 ≤ 144) :
    (outputField s off).base.toNat = (s.reg 11#5).toNat + off := by
  have valid := h.outputValid
  change (s.reg 11#5).toNat + 144 ≤ 2^64 at valid
  change (s.reg 11#5 + BitVec.ofNat 64 off).toNat = _
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2^64),
    Nat.mod_eq_of_lt (by omega)]

theorem output_field_valid {s : CPU} (h : CallerMemory s) (off : Nat) (fits : off + 48 ≤ 144) :
    (outputField s off).Valid := by
  have valid := h.outputValid
  change (s.reg 11#5).toNat + 144 ≤ 2^64 at valid
  change (outputField s off).base.toNat + 48 ≤ 2^64
  rw [output_field_address h off fits]
  omega

theorem output_field_subset {s : CPU} (h : CallerMemory s) (off : Nat) (fits : off + 48 ≤ 144)
    (p : Addr) (hit : (outputField s off).Contains p) : (callerOutput s).Contains p := by
  change (outputField s off).base.toNat ≤ p.toNat ∧ p.toNat < (outputField s off).base.toNat + 48 at hit
  rw [output_field_address h off fits] at hit
  change (s.reg 11#5).toNat ≤ p.toNat ∧ p.toNat < (s.reg 11#5).toNat + 144
  omega

theorem output_field_separate {base : Addr} {s : CPU} (h : CallerMemory s) (img : CallerImage base s)
    (off : Nat) (fits : off + 48 ≤ 144) :
    (outputField s off).Disjoint (linkedLiteral base .one) := by
  intro p both
  exact img.separated p (Or.inr (output_field_subset h off fits p both.1))
    (Or.inr (Or.inr ⟨.one, both.2⟩))

theorem output_fields_disjoint {s : CPU} (h : CallerMemory s) (a b : Nat)
    (apart : a + 48 ≤ b) (fits : b + 48 ≤ 144) :
    (outputField s a).Disjoint (outputField s b) := by
  intro p both
  rcases both with ⟨left, right⟩
  change (outputField s a).base.toNat ≤ p.toNat ∧ p.toNat < (outputField s a).base.toNat + 48 at left
  change (outputField s b).base.toNat ≤ p.toNat ∧ p.toNat < (outputField s b).base.toNat + 48 at right
  rw [output_field_address h a (by omega)] at left
  rw [output_field_address h b fits] at right
  omega

theorem caller_output_word {s : CPU} (h : CallerMemory s) (writable : OutputWritable s) (off n : Nat)
    (fits : off + 48 ≤ 144) (aligned : off % 8 = 0) (lim : n < 6) :
    (Access.write ((outputField s off).base + BitVec.ofNat 64 (8 * n)) .double).permitted s.mem = true := by
  change (Access.write (s.reg 11#5 + BitVec.ofNat 64 off + BitVec.ofNat 64 (8*n)) .double).permitted s.mem = true
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply write_region s.mem _ h.outputValid writable .double (off + 8*n)
  · change off + 8*n + 8 ≤ 144
    omega
  · exact h.outputAlign
  · change (off + 8*n) % 8 = 0
    omega

theorem caller_one_permissions {base : Addr} {s u : CPU} (h : CallerMemory s) (img : CallerImage base s)
    (writable : OutputWritable s) (site : OneSite) (off : Nat) (fits : off + 48 ≤ 144) (aligned : off % 8 = 0)
    (dst : site.destination u = (outputField s off).base)
    (carry : ∀ a : Access, a.permitted s.mem = true → a.permitted u.mem = true) :
    OnePermissions site base u := by
  refine ⟨img.validLiteral .one, ?_, ?_, ?_, ?_⟩
  · rw [dst]
    exact output_field_valid h off fits
  · rw [dst]
    exact output_field_separate h img off fits
  · intro n lim
    apply carry
    apply read_region s.mem _ (img.validLiteral .one) (img.readLiteral .one) .double (8*n)
    · change 8*n + 8 ≤ 48
      omega
    · exact img.alignedLiteral .one
    · change (8*n) % 8 = 0
      omega
  · intro n lim
    rw [dst]
    exact carry _ (caller_output_word h writable off n fits aligned lim)

theorem one_carries_access (site : OneSite) (s : CPU) (a : Access) (allowed : a.permitted s.mem = true) :
    a.permitted (storeOneState site s).mem = true := by
  have loop (u : CPU) (n : Nat) (grant : a.permitted u.mem = true) :
      a.permitted (runCopy u n).mem = true := by
    induction n with
    | zero => exact grant
    | succ n ih => exact run_permitted_after copyLoop (runCopy u n) a ih
  exact loop _ 6 (run_permitted_after site.setup s a allowed)

theorem zero_carries_access (s : CPU) (n : Nat) (a : Access) (allowed : a.permitted s.mem = true) :
    a.permitted (zeroLoop s n).mem = true := by
  induction n with
  | zero => exact allowed
  | succ n ih => exact run_permitted_after zeroCycle (zeroLoop s n) a ih

theorem infinity_jump_stack (v : CPU) :
    (execute [infinityJump] v).reg 2#5 = v.reg 2#5 := by
  rw [infinity_jump_effect]
  rfl

theorem infinity_jump_carries_access (s : CPU) (a : Access)
    (allowed : a.permitted (infinityYState s).mem = true) :
    a.permitted (infinityJumped s).mem = true := by
  unfold infinityJumped infinityZState
  exact run_permitted_after [infinityJump] _ a
    (zero_carries_access _ 6 a (run_permitted_after zeroSetup _ a allowed))

theorem infinity_return_stack (s : CPU) :
    (infinityReturned s).reg 2#5 = (infinityJumped s).reg 2#5 + 320#64 :=
  (returned_effect true _).2.1

theorem caller_infinity_permissions {base : Addr} {s : CPU} (h : CallerMemory s) (img : CallerImage base s)
    (writable : OutputWritable s)
    (pos : (infinityAfterTail (entryLoaded s)).pc = base + 0x7c#64) :
    InfinityReturnPermissions base (infinityAfterTail (entryLoaded s)) ∧
      (infinityReturned (infinityAfterTail (entryLoaded s))).reg 2#5 = s.reg 2#5 := by
  let u := infinityAfterTail (entryLoaded s)
  have origin : u.reg 18#5 = s.reg 11#5 :=
    (infinity_after_tail_registers (entryLoaded s)).2.trans (entry_facts s).output
  have carry (a : Access) (grant : a.permitted s.mem = true) : a.permitted u.mem = true := by
    rw [infinity_tail_cursor.2]
    exact capture_carries_access s a grant
  have x : OnePermissions .infinityX base u := caller_one_permissions h img writable .infinityX 0 (by decide) (by decide)
    (by simpa only [OneSite.destination, outputField, BitVec.add_zero] using origin) carry
  have dx := one_store_exit .infinityX base u pos x.sourceValid x.destValid x.separate
  have y : OnePermissions .infinityY base (infinityXState u) :=
    caller_one_permissions h img writable .infinityY 48 (by decide) (by decide)
      (by change (infinityXState u).reg 18#5 + 48#64 = s.reg 11#5 + 48#64; exact congrArg (· + 48#64) (dx.2.2.trans origin))
      (fun a grant => one_carries_access .infinityX u a (carry a grant))
  have dy := one_store_exit .infinityY base (infinityXState u) dx.1 y.sourceValid y.destValid y.separate
  have dz := zero_store_exit base (infinityYState u) dy.1
  have carryY (a : Access) (grant : a.permitted s.mem = true) : a.permitted (infinityYState u).mem = true :=
    one_carries_access .infinityY (infinityXState u) a (one_carries_access .infinityX u a (carry a grant))
  have jumpSP : (infinityJumped u).reg 2#5 = s.reg 2#5 - 320#64 :=
    (infinity_jump_stack (infinityZState u)).trans (dz.2.trans (dy.2.1.trans (dx.2.1.trans
      (infinity_tail_cursor (s := s)).1)))
  refine ⟨⟨x, y, ?_, ?_⟩, ?_⟩
  · intro n lim
    have dest : (infinityYState u).reg 18#5 = s.reg 11#5 := dy.2.2.trans (dx.2.2.trans origin)
    change (Access.write ((infinityYState u).reg 18#5 + 96#64 + BitVec.ofNat 64 (8*n)) .double).permitted (infinityYState u).mem = true
    rw [dest]
    exact carryY _ (caller_output_word h writable 96 n (by decide) (by decide) lim)
  · intro slot member
    rw [jumpSP]
    exact infinity_jump_carries_access u _ (carryY _ (caller_restore_grants h slot member))
  · exact (infinity_return_stack u).trans ((congrArg (· + 320#64) jumpSP).trans
      (BitVec.sub_add_cancel _ _))

end Crypto.BlsG1Uncompress.RISCV64
