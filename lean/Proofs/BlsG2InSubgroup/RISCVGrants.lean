import Proofs.BlsG2InSubgroup.RISCVResources

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 7500000

namespace Crypto.BlsG2InSubgroup.RISCV64
open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations DataGrants)
open Crypto.BlsG2InSubgroupImage
open Crypto.Baseline (Region)
open Crypto.HMACSHA256.ARM64 (writeWords read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlots)

open Crypto.RISCV64 (MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (BorrowAgreement)
open Crypto.RISCV64.Linked (Loaded Replay Scheduled)
open Crypto.Keccak256 (byteLength)

variable {scope : BorrowScope} {p : Addr} {P : Addr → Prop}
  {env : MemorySchedule P} {tick : Nat} {m m' : Machine}
  {s t : CPU} {e f : Trace} {base : Addr}

variable {entry u v a b : CPU} {ctx : Ambient scope} {last : Machine}

open Crypto.BlsG2Double (pointRegion readPoint decode)
open Crypto.BlsG2Mul (Holds Canonical)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_region_contains_offset)
open Crypto.BlsG2Mul.Standard.RISCV64 (Suffix)

variable {c : Resources base} {k : Callee} {i j : Slot} {r : Region}

theorem within (k : Callee) : usage k ≤ 3424 := by cases k <;> decide

def child (s : CPU) (k : Callee) := stackRegion (s.reg 2) (usage k)

structure Nested (c : Resources base) (s : CPU) (k : Callee) extends Stable c s where
  pc : s.pc = target c.cpu.pc k
  sp : s.reg 2 = c.cpu.reg 2 - BitVec.ofNat 64 (reserveSize k)
  link : (s.reg 1).toNat % 2 = 0

namespace Nested

theorem aligned (h : Nested c s k) : (s.reg 2).toNat % 16 = 0 := by
  have := c.available
  have := c.aligned
  rw [h.sp, BitVec.toNat_sub]
  cases k <;> simp only [usage,reserveSize,low,BitVec.toNat_ofNat] <;> omega

theorem shared (h : Nested c s k) (p : Addr) (hit : subgroupStatic (target c.cpu.pc k) s p k) :
    (scopeAt c.cpu).shared p := .inr (.inl ⟨k,s,h.pc,hit⟩)

theorem tables (h : Nested c s k) : Tables (target c.cpu.pc k) s k :=
  c.tables k s h.pc (fun p a => h.outside p (fun e => c.separate p e (h.shared p a)))

theorem readPool (h : Nested c s k) (p : Addr) (a : subgroupPools (target c.cpu.pc k) s p k) :
    s.mem.canRead p 1 = true := h.readable p 1 (c.pools k s h.pc p a)

theorem available (h : Nested c s k) : usage k ≤ (s.reg 2).toNat := by
  have ok := c.available
  rw [h.sp,BitVec.toNat_sub]
  cases k <;> simp only [usage,reserveSize,low,BitVec.toNat_ofNat] <;> omega

theorem valid (h : Nested c s k) : (child s k).Valid :=
  Crypto.HMACSHA256.stackRegion_valid _ _ h.available

theorem area (h : Nested c s k) :
    child s k = slice (stack c.cpu) (low k - usage k) (usage k) := by
  unfold child stack stackRegion slice
  rw [h.sp]
  congr 1
  cases k <;> simp only [usage,low,reserveSize] <;> bv_omega

theorem fits (k : Callee) (s : CPU) : (low k - usage k) + usage k ≤ (stack s).bytes := by
  change _ ≤ 4048
  cases k <;> decide

theorem positive (k : Callee) : 0 < usage k := by cases k <;> decide

theorem inside (h : Nested c s k) (p : Addr) (hit : (child s k).Contains p) :
    (stack c.cpu).Contains p := by
  rw [h.area] at hit
  exact slice_inside _ _ _ c.stack_valid (fits k c.cpu) (positive k) p hit

theorem away (h : Nested c s k) : (child s k).Disjoint (frame c.cpu) := by
  rw [h.area,c.frame_eq]
  apply slices_disjoint _ _ _ _ _ c.stack_valid
  · cases k <;> decide
  · change _ ≤ 4048;decide
  · exact positive k
  · decide

theorem safe (h : Nested c s k) (i : Slot) (alive : k = .signed → i ≠ .result) :
    (child s k).Disjoint (slot c.cpu i) := by
  rw [h.area]
  exact c.childApart k i alive

theorem apart (h : Nested c s k) (i : Slot) (ne : k ≠ .signed := by decide) :
    (child s k).Disjoint (slot c.cpu i) := h.safe i (fun eq => (ne eq).elim)

theorem publicStack (h : Nested c s k) (a : ∀ p, r.Contains p → (scopeAt c.cpu).shared p) :
    (child s k).Disjoint r :=
  fun p u => c.separate p (.inl (h.inside p u.1)) (a p u.2)

theorem publicSlot (h : Nested c s k) (x : i ≠ .input)
    (a : ∀ p, r.Contains p → (scopeAt c.cpu).shared p) :
    (slot c.cpu i).Disjoint r :=
  fun p u => c.separate p (.inl (c.inStack i x p u.1)) (a p u.2)

theorem readStack (h : Nested c s k) (p : Addr) (a : (child s k).Contains p) :
    s.mem.canRead p 1 = true := h.readable p 1 (c.readStack p (h.inside p a))

theorem writeStack (h : Nested c s k) (p : Addr) (a : (child s k).Contains p) :
    s.mem.canWrite p 1 = true := h.writable p (.inl (h.inside p a))

theorem readSlot (h : Nested c s k) (i : Slot) (p : Addr) (a : (slot c.cpu i).Contains p) :
    s.mem.canRead p 1 = true := h.readable p 1 (c.reads i p a)

theorem writeSlot (h : Nested c s k) (x : i ≠ .input) (p : Addr) (a : (slot c.cpu i).Contains p) :
    s.mem.canWrite p 1 = true := h.writable p (.inl (c.inStack i x p a))



theorem ram (h : Nested c s k) : RAMWindow (child s k).base (usage k) := by
  rw [h.area]
  exact c.stackRAM.offset (k := low k - usage k) (by cases k <;> decide) (positive k)

end Nested

theorem return_aligned (c : Resources base) (n : Site) :
    (atIndex c.cpu.pc (n.val+1)).toNat % 2 = 0 := by
  have off : ∀ i : Site, (BitVec.ofNat 64 (startOffset (i.val+1))).toNat % 2 = 0 := by decide +kernel
  unfold atIndex
  rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64),Nat.add_mod,c.baseEven,off]

#print axioms Nested.area
#print axioms return_aligned
end Crypto.BlsG2InSubgroup.RISCV64
