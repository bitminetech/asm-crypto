import Proofs.BlsG2InSubgroup.RISCVPermission
import Proofs.BlsG2InSubgroup.RISCVReadable
import Proofs.BlsG2InSubgroup.RISCVTables
import Proofs.BlsG2InSubgroup.RISCVPublic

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

def usage : Callee → Nat
  | .signed => 2864
  | .psi => 2048
  | .psi2 => 1952
  | .double => 896
  | .add => 2064
  | .neg => 224

def low : Callee → Nat
  | .signed => 2864
  | _ => 2576

def reserveSize (k : Callee) := 3488 - low k
def flagRegion (s : CPU) : Region := ⟨s.reg 11,8⟩

def loc (s : CPU) := locations (s.reg 10) (s.reg 2-624#64) (s.reg 2-912#64)
def stack (s : CPU) := stackRegion (s.reg 2) 3488
def slot (s : CPU) (i : Slot) := pointRegion (loc s i)
def inputPoint (s : CPU) := decode (readPoint s.mem (loc s .input))

def scopeAt (entry : CPU) : BorrowScope where
  shared p := codeBytes entry p ∨
    (∃ k s, s.pc = target entry.pc k ∧ subgroupStatic (target entry.pc k) s p k) ∨
    (slot entry .input).Contains p
  exclusive p := (stack entry).Contains p ∨ (flagRegion entry).Contains p

structure Resources (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  aligned : (cpu.reg 2).toNat % 16 = 0
  returnAligned : (cpu.reg 1).toNat % 2 = 0
  layout : Buffers (cpu.reg 10) (cpu.reg 2-624#64) (cpu.reg 2-912#64)
  available : 3488 ≤ (cpu.reg 2).toNat
  flagValid : (flagRegion cpu).Valid
  flagAligned : (cpu.reg 11).toNat % 8 = 0
  flagRAM : RAMWindow (cpu.reg 11) 8
  flagApart : (stack cpu).Disjoint (flagRegion cpu)
  inStack : ∀ i, i ≠ .input → ∀ p, (slot cpu i).Contains p → (stack cpu).Contains p
  childApart : ∀ k i, (k = .signed → i ≠ .result) →
    (slice (stack cpu) (low k - usage k) (usage k)).Disjoint (slot cpu i)
  savedApart : ∀ i, (frame cpu).Disjoint (slot cpu i)
  stackRAM : RAMWindow (stack cpu).base 3488
  slotRAM : ∀ i, RAMWindow (slot cpu i).base 288
  program : Program (scopeAt cpu) cpu cpu
  baseEven : cpu.pc.toNat % 2 = 0
  padding : Suffix cpu.mem cpu.pc riscvInstructions #[0x13,0x00]
  separate : ∀ p, (scopeAt cpu).exclusive p → ¬(scopeAt cpu).shared p
  tables : ∀ k (s : CPU), s.pc = target cpu.pc k →
    (∀ p, subgroupStatic (target cpu.pc k) s p k → s.mem.cells p = cpu.mem.cells p) →
    Tables (target cpu.pc k) s k
  reads : ∀ i p, (slot cpu i).Contains p → cpu.mem.canRead p 1 = true
  pools : ∀ k (s : CPU), s.pc = target cpu.pc k →
    ∀ p, subgroupPools (target cpu.pc k) s p k → cpu.mem.canRead p 1 = true
  readStack : ∀ p, (stack cpu).Contains p → cpu.mem.canRead p 1 = true
  writes : ∀ p, (scopeAt cpu).exclusive p → cpu.mem.canWrite p 1 = true
  canonical : Canonical cpu.mem (loc cpu .input)

variable {c : Resources base}

structure Stable (c : Resources base) (s : CPU) : Prop where
  perms : ∀ p, s.mem.perm p = c.cpu.mem.perm p
  readable : Readable c.cpu s
  outside : ∀ p, ¬(scopeAt c.cpu).exclusive p → s.mem.cells p = c.cpu.mem.cells p

theorem stable (c : Resources base) : Stable c c.cpu :=
  ⟨fun _ => rfl, fun _ _ h => h,fun _ _ => rfl⟩

theorem Stable.advance (h : Stable c s) (run : Physical c.cpu ctx tick m s a e m' t b)
    (frame : ∀ p, ¬(scopeAt c.cpu).exclusive p → t.mem.cells p = s.mem.cells p) :
    Stable c t :=
  ⟨fun p => (run.perm p).trans (h.perms p),run.readable.trans h.readable,
    fun p a => (frame p a).trans (h.outside p a)⟩

theorem Stable.program (h : Stable c s) : Program (scopeAt c.cpu) c.cpu s :=
  c.program.lift (fun p x => (h.outside p (fun e => c.separate p e (.inl x))).symm)

theorem Stable.writable (h : Stable c s) (p : Addr) (a : (scopeAt c.cpu).exclusive p) :
    s.mem.canWrite p 1 = true := by
  simp only [Arm64.Memory.canWrite, allPerm_eq_of_perm h.perms (fun x => x.w && !x.x)]
  exact c.writes p a

theorem Resources.stack_valid (c : Resources base) : (stack c.cpu).Valid :=
  stackRegion_valid _ _ c.available

theorem Resources.frame_eq (c : Resources base) : frame c.cpu = slice (stack c.cpu) 3440 48 := by
  change (⟨c.cpu.reg 2 - 48#64,48⟩ : Region) = ⟨c.cpu.reg 2 - 3488#64 + 3440#64,48⟩
  congr 1;bv_omega

theorem Resources.frame_valid (c : Resources base) : (frame c.cpu).Valid := by
  rw [c.frame_eq]
  exact slice_valid _ 3440 48 c.stack_valid (by change 3440+48 ≤ 3488; decide) (by decide)

theorem Resources.frame_inside (c : Resources base) (p : Addr) (h : (frame c.cpu).Contains p) :
    (stack c.cpu).Contains p := by
  rw [c.frame_eq] at h
  exact slice_inside _ _ _ c.stack_valid (by change 3440+48 ≤ 3488;decide) (by decide) p h

#print axioms Stable.advance

end Crypto.BlsG2InSubgroup.RISCV64
