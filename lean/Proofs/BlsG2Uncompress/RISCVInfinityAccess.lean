import Proofs.BlsG2Uncompress.RISCVHeaderAccess
import Proofs.BlsG2Uncompress.RISCVInfinityValues

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsG2Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline (Region)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsFp12Conjugate.RISCV64 (runCopy copyLoop)
open Crypto.AES128CTR.RISCV64 (run_permitted_after)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

open Crypto.BlsG1Uncompress.RISCV64 (zeroLoop zeroCycle)

def oneRegion (base : Addr) : Region := ⟨base + BitVec.ofNat 64 riscvOneDelta, 48⟩

structure OneArea (base : Addr) (s : CPU) : Prop where
  valid : (oneRegion base).Valid
  aligned : (oneRegion base).base.toNat % 8 = 0
  read : ∀ p, (oneRegion base).Contains p → s.mem.canRead p 1 = true
  disjoint : (callerOutput s).Disjoint (oneRegion base)

def outputField (s : CPU) (off : Nat) : Region := ⟨s.reg 11#5 + BitVec.ofNat 64 off, 48⟩

theorem output_field_address {s : CPU} (h : CallerMemory s) (off : Nat) (fits : off + 48 ≤ 288) :
    (outputField s off).base.toNat = (s.reg 11#5).toNat + off := by
  have valid := h.outputValid
  change (s.reg 11#5).toNat + 288 ≤ 2^64 at valid
  change (s.reg 11#5 + BitVec.ofNat 64 off).toNat = _
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2^64),
    Nat.mod_eq_of_lt (by omega)]

theorem output_field_valid {s : CPU} (h : CallerMemory s) (off : Nat) (fits : off + 48 ≤ 288) :
    (outputField s off).Valid := by
  have valid := h.outputValid
  change (s.reg 11#5).toNat + 288 ≤ 2^64 at valid
  change (outputField s off).base.toNat + 48 ≤ 2^64
  rw [output_field_address h off fits]
  omega

theorem output_field_subset {s : CPU} (h : CallerMemory s) (off : Nat) (fits : off + 48 ≤ 288)
    (p : Addr) (hit : (outputField s off).Contains p) : (callerOutput s).Contains p := by
  change (outputField s off).base.toNat ≤ p.toNat ∧ p.toNat < (outputField s off).base.toNat + 48 at hit
  rw [output_field_address h off fits] at hit
  change (s.reg 11#5).toNat ≤ p.toNat ∧ p.toNat < (s.reg 11#5).toNat + 288
  omega

theorem output_field_separate {base : Addr} {s : CPU} (h : CallerMemory s) (img : OneArea base s)
    (off : Nat) (fits : off + 48 ≤ 288) :
    (outputField s off).Disjoint (oneRegion base) := by
  intro p both
  exact img.disjoint p ⟨output_field_subset h off fits p both.1, both.2⟩

theorem output_fields_disjoint {s : CPU} (h : CallerMemory s) (a b : Nat)
    (apart : a + 48 ≤ b) (fits : b + 48 ≤ 288) :
    (outputField s a).Disjoint (outputField s b) := by
  intro p both
  rcases both with ⟨left, right⟩
  change (outputField s a).base.toNat ≤ p.toNat ∧ p.toNat < (outputField s a).base.toNat + 48 at left
  change (outputField s b).base.toNat ≤ p.toNat ∧ p.toNat < (outputField s b).base.toNat + 48 at right
  rw [output_field_address h a (by omega)] at left
  rw [output_field_address h b fits] at right
  omega

theorem caller_output_word {s : CPU} (h : CallerMemory s) (writable : OutputWritable s) (off n : Nat)
    (fits : off + 48 ≤ 288) (aligned : off % 8 = 0) (lim : n < 6) :
    (Access.write ((outputField s off).base + BitVec.ofNat 64 (8 * n)) .double).permitted s.mem = true := by
  change (Access.write (s.reg 11#5 + BitVec.ofNat 64 off + BitVec.ofNat 64 (8*n)) .double).permitted s.mem = true
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply write_region s.mem _ h.outputValid writable .double (off + 8*n)
  · change off + 8*n + 8 ≤ 288
    omega
  · exact h.outputAlign
  · change (off + 8*n) % 8 = 0
    omega

theorem caller_one_permissions {base : Addr} {s u : CPU} (h : CallerMemory s) (img : OneArea base s)
    (writable : OutputWritable s) (site : OneSite) (off : Nat) (fits : off + 48 ≤ 288) (aligned : off % 8 = 0)
    (dst : site.destination u = (outputField s off).base)
    (carry : ∀ a : Access, a.permitted s.mem = true → a.permitted u.mem = true) :
    OnePermissions site base u := by
  refine ⟨img.valid, ?_, ?_, ?_, ?_⟩
  · rw [dst]
    exact output_field_valid h off fits
  · rw [dst]
    exact output_field_separate h img off fits
  · intro n lim
    apply carry
    apply read_region s.mem _ (img.valid) (img.read) .double (8*n)
    · change 8*n + 8 ≤ 48
      omega
    · exact img.aligned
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

theorem zero_state_carries_access (site : ZeroSite) (s : CPU) (a : Access)
    (allowed : a.permitted s.mem = true) : a.permitted (storeZeroState site s).mem = true :=
  zero_carries_access _ _ a (run_permitted_after (zeroSetup site) s a allowed)

theorem caller_zero_write {s : CPU} (h : CallerMemory s) (writable : OutputWritable s)
    (off n : Nat) (fits : off + 8*n + 8 ≤ 288) (aligned : off % 8 = 0) :
    (Access.write (s.reg 11#5 + BitVec.ofNat 64 off + BitVec.ofNat 64 (8*n)) .double).permitted s.mem = true := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply write_region s.mem _ h.outputValid writable .double (off + 8*n)
  · exact fits
  · exact h.outputAlign
  · change (off + 8*n) % 8 = 0
    omega

theorem infinity_return_stack (s : CPU) :
    (infinityReturned s).reg 2#5 = (infinityJumped s).reg 2#5 + 512#64 :=
  (returned_effect true _).2.1

theorem caller_infinity_permissions {base : Addr} {s : CPU} (h : CallerMemory s) (img : OneArea base s)
    (writable : OutputWritable s)
    (pos : (infinityAfterTail (entryLoaded s)).pc = base + 0xac#64) :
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
  have outputX : (xLow u).reg 18#5 = s.reg 11#5 := dx.2.2.trans origin
  have carryX (a : Access) (grant : a.permitted s.mem = true) : a.permitted (xLow u).mem = true :=
    one_carries_access .infinityX u a (carry a grant)
  have xh : ZeroPermissions .infinityX (xLow u) := by
    intro n small
    change n < 6 at small
    change (Access.write ((xLow u).reg 18#5 + 48#64 + BitVec.ofNat 64 (8*n)) .double).permitted _ = true
    rw [outputX]
    exact carryX _ (caller_zero_write h writable 48 n (by omega) (by decide))
  have outputXH : (xWritten u).reg 18#5 = s.reg 11#5 :=
    (zero_keeps_output .infinityX (xLow u)).trans outputX
  have carryXH (a : Access) (grant : a.permitted s.mem = true) : a.permitted (xWritten u).mem = true :=
    zero_state_carries_access .infinityX (xLow u) a (carryX a grant)
  have y : OnePermissions .infinityY base (xWritten u) :=
    caller_one_permissions h img writable .infinityY 96 (by decide) (by decide)
      (congrArg (· + 96#64) outputXH) carryXH
  have dh := zero_store_exit .infinityX base (xLow u) dx.1
  have dy := one_store_exit .infinityY base (xWritten u) dh.1 y.sourceValid y.destValid y.separate
  have outputY : (yLow u).reg 18#5 = s.reg 11#5 := dy.2.2.trans outputXH
  have carryY (a : Access) (grant : a.permitted s.mem = true) : a.permitted (yLow u).mem = true :=
    one_carries_access .infinityY (xWritten u) a (carryXH a grant)
  have yz : ZeroPermissions .infinityYZ (yLow u) := by
    intro n small
    change n < 18 at small
    change (Access.write ((yLow u).reg 18#5 + 144#64 + BitVec.ofNat 64 (8*n)) .double).permitted _ = true
    rw [outputY]
    exact carryY _ (caller_zero_write h writable 144 n (by omega) (by decide))
  have stores : StorePermissions base u := ⟨x, xh, y, yz⟩
  have jumpSP : (infinityJumped u).reg 2#5 = s.reg 2#5 - 512#64 :=
    (infinity_jump_stack (infinityStored u)).trans
      ((store_effect u pos stores).stack.trans (infinity_tail_cursor (s := s)).1)
  refine ⟨⟨stores, ?_⟩, ?_⟩
  · intro slot member
    rw [jumpSP]
    exact run_permitted_after [infinityJump] (infinityStored u) _
      (zero_state_carries_access .infinityYZ (yLow u) _ (carryY _ (caller_restore_grants h slot member)))
  · exact (infinity_return_stack u).trans ((congrArg (· + 512#64) jumpSP).trans
      (BitVec.sub_add_cancel _ _))

#print axioms output_field_address
#print axioms output_field_valid
#print axioms output_field_subset
#print axioms output_field_separate
#print axioms output_fields_disjoint
#print axioms caller_output_word
#print axioms caller_one_permissions
#print axioms one_carries_access
#print axioms zero_carries_access
#print axioms infinity_jump_stack
#print axioms zero_state_carries_access
#print axioms caller_zero_write
#print axioms infinity_return_stack
#print axioms caller_infinity_permissions

end Crypto.BlsG2Uncompress.RISCV64
