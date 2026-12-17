import Proofs.KzgComputeCellsAndKzgProofs.ARMImage
import Proofs.KzgComputeCellsAndKzgProofs.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64

variable {rom : Crypto.Baseline.Region → Prop}
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

structure Invocation (rom : Region → Prop) (base : Word) (s : State) (n : Nat) : Prop where
  pc : s.pc = base
  mapping : Allocation (buffers s n) (frame s) (Fixed rom base s)
  image : LoadedImage rom base s
  enough : 2560 ≤ (s.sp).toNat
  stackAlign : (s.sp).toNat % 16 = 0
  link : (s.readReg64 .lr).toNat % 4 = 0
  header : (s.mem.read64 (s.readReg64 .x2)).toNat = n
  live : s.status = .Running
  readable : ∀ p, (scope rom base s n).protected p → s.mem.canRead p 1 = true
  writable : ∀ p, (scope rom base s n).exclusive p → s.mem.canWrite p 1 = true

variable {base : Word} {s u : State} {n : Nat} (c : Invocation rom base s n)

include c in
theorem Invocation.parent (fit : required ≤ n) : Parent s n :=
  ⟨c.enough,c.mapping.toValid,fit⟩

theorem count_listed (base : Word) (s : State) : Fixed rom base s (countArea base) := by
  apply Or.inr
  apply Or.inl
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))

structure AtCall (c : Invocation rom base s n) (u : State) : Prop where
  fit : required ≤ n
  fixed : SameImage rom base s u
  stack : u.sp = localStack s
  link : (u.readReg64 .lr).toNat % 4 = 0
  live : u.status = .Running
  read : ∀ p, (scope rom base s n).protected p → u.mem.canRead p 1 = true
  write : ∀ p, (scope rom base s n).exclusive p → u.mem.canWrite p 1 = true

namespace AtCall
variable {c : Invocation rom base s n} (h : AtCall c u)
include h

theorem parent : Parent s n := c.parent h.fit

theorem ready : (buffers s n).Ready := h.parent.ready

theorem count : u.mem.read64 (countAddress base) = 4096 := by
  have listed := count_listed (rom := rom) base s
  rw [← c.image.count]
  apply read64_eq_of_cells
  intro i
  have inside := caller_region_contains_offset _ (c.mapping.constantsValid _ listed) i.val i.isLt
  exact (h.fixed _ listed _ inside).1

theorem room : 464 ≤ (u.sp).toNat := by
  have enough := c.enough
  rw [h.stack,localStack,BitVec.toNat_sub_of_le (by change 96 ≤ (s.sp).toNat;omega)]
  change 464 ≤ (s.sp).toNat - 96
  omega

theorem align : (u.sp).toNat % 16 = 0 := by
  have enough := c.enough
  have aligned := c.stackAlign
  rw [h.stack,localStack,BitVec.toNat_sub_of_le (by change 96 ≤ (s.sp).toNat;omega)]
  change ((s.sp).toNat - 96) % 16 = 0
  omega

end AtCall

end Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64
