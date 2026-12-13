import Proofs.Ed25519Verify.RISCV64EntryPrefix
import Proofs.Ed25519Verify.RISCV64ExitRun

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.FePow.RISCV64 (ByteArea)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint)
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Contained Environment)
open Crypto.ARM64.Imported (caller_region_contains_offset address_reconstruct allPerm_true_iff)

def slot (s : CPU) (off len : Nat) : Region :=
  ⟨s.reg 2#5 + BitVec.ofNat 64 off, len⟩

def flagArea (s : CPU) : Region := ⟨s.reg 13#5, 8⟩
def workArea (s : CPU) : Region := regionSlice (rootFrame s) 0 1888

def proofScope (root : CPU) (ambient : BorrowScope) : BorrowScope :=
  ⟨ambient.protected, fun p => (rootFrame root).Contains p ∨ (flagArea root).Contains p⟩

def workScope (root : CPU) (ambient : BorrowScope) : BorrowScope :=
  ⟨ambient.protected, fun p => (workArea root).Contains p ∨ (flagArea root).Contains p⟩

structure WriteArea (scope : BorrowScope) (s : CPU) (r : Region) : Prop where
  ram : RAMWindow r.base r.bytes
  owns : ∀ p, r.Contains p → scope.exclusive p
  write : ∀ p, r.Contains p → s.mem.canWrite p 1 = true

theorem proofContained {root : CPU} {ambient : BorrowScope} {base text}
    (q : CallerInput base ambient root text) (flag : WriteArea ambient root (flagArea root)) :
    Contained (proofScope root ambient) ambient := by
  have own (p : Addr) (h : (proofScope root ambient).exclusive p) : ambient.exclusive p :=
    h.elim (q.ownsStack p) (flag.owns p)
  exact ⟨fun p h => h.elim id (fun h => .inr (own p h)), own⟩

theorem workContained {root : CPU} {ambient : BorrowScope} {base text}
    (q : CallerInput base ambient root text) :
    Contained (workScope root ambient) (proofScope root ambient) := by
  have own (p : Addr) (h : (workScope root ambient).exclusive p) : (proofScope root ambient).exclusive p :=
    h.elim (fun hit => .inl (regionSlice_inside _ 0 1888 q.frame.noWrap (by change 1888 ≤ 2000; decide) p hit)) Or.inr
  exact ⟨fun p h => h.elim Or.inl (fun h => .inr (own p h)), own⟩

def CallerInput.proofInput {root : CPU} {ambient : BorrowScope} {base text}
    (q : CallerInput base ambient root text) : CallerInput base (proofScope root ambient) root text :=
  ⟨q.pc, q.aligned, q.stackAlign, q.space, q.frame, fun _ => Or.inl, q.stackRead,
    q.stackWrite, q.image, fun p h => .inl (q.holds p h), q.wrapper, q.codeApart⟩

set_option maxRecDepth 4096 in
theorem slotSlice {root s : CPU} (sp : s.reg 2#5 = root.reg 2#5 - 720#64) (off n : Nat) :
    regionSlice (rootFrame root) (1280 + off) n = slot s off n := by
  unfold regionSlice rootFrame Crypto.HMACSHA256.stackRegion slot
  congr 1
  rw [BitVec.ofNat_add, sp]
  bv_omega

set_option maxRecDepth 4096 in
theorem childSlice {root s : CPU} (sp : s.reg 2#5 = root.reg 2#5 - 720#64)
    {n : Nat} (fits : n ≤ 1280) :
    regionSlice (rootFrame root) (1280 - n) n = ⟨s.reg 2#5 - BitVec.ofNat 64 n, n⟩ := by
  have offset : BitVec.ofNat 64 (1280 - n) + BitVec.ofNat 64 n = 1280#64 := by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel fits]
  unfold regionSlice rootFrame Crypto.HMACSHA256.stackRegion
  congr 1
  rw [sp]
  bv_omega

structure RootStack (root s : CPU) : Prop where
  ram : RAMWindow (rootFrame root).base 2000
  aligned : (root.reg 2#5).toNat % 16 = 0
  enough : 2000 ≤ (root.reg 2#5).toNat
  readable : ∀ p, (rootFrame root).Contains p → s.mem.canRead p 1 = true
  writable : ∀ p, (rootFrame root).Contains p → s.mem.canWrite p 1 = true

theorem RootStack.slice {root s : CPU} (stack : RootStack root s) (off n : Nat)
    (fit : off + n ≤ 2000) (positive : 0 < n) (aligned : off % 8 = 0) :
    ByteArea s (regionSlice (rootFrame root) off n).base n := by
  have valid := stack.ram.offset fit positive
  have addr : ((rootFrame root).base + BitVec.ofNat 64 off).toNat % 8 = 0 := by
    change (root.reg 2#5 - 2000#64 + BitVec.ofNat 64 off).toNat % 8 = 0
    have a := stack.aligned
    bv_omega
  refine ⟨valid, addr, ?_, ?_⟩
  · intro i hi
    exact stack.readable _ (regionSlice_inside _ off n stack.ram.noWrap fit _
      (caller_region_contains_offset (regionSlice (rootFrame root) off n) valid.noWrap i hi))
  · intro i hi
    exact stack.writable _ (regionSlice_inside _ off n stack.ram.noWrap fit _
      (caller_region_contains_offset (regionSlice (rootFrame root) off n) valid.noWrap i hi))

set_option maxRecDepth 8192 in
theorem RootStack.advance {root s out : CPU} {scope env tick m events next}
    (stack : RootStack root s) (path : Progress scope env tick m s events next out)
    (holds : ∀ p, (rootFrame root).Contains p → scope.protected p) : RootStack root out := by
  refine ⟨stack.ram, stack.aligned, stack.enough, ?_, ?_⟩
  · intro p hp
    exact path.ran.keepsReadable (holds p hp) (stack.readable p hp)
  · intro p hp
    unfold Arm64.Memory.canWrite
    apply (allPerm_true_iff _ _ _ _).mpr
    intro i hi
    have zero : i = 0 := by omega
    subst i
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    rw [path.ran.keepsPermissions (holds p hp)]
    have old := (allPerm_true_iff _ _ _ _).mp (stack.writable p hp) 0 (by decide)
    simpa only [BitVec.add_zero] using old

end Crypto.Ed25519.Verify.RISCV64
