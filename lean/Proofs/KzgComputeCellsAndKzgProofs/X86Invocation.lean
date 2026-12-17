import Proofs.KzgComputeCellsAndKzgProofs.X86Image
import Proofs.KzgComputeCellsAndKzgProofs.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.X86_64

variable {rom : Crypto.Baseline.Region → Prop}
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

structure Invocation (rom : Region → Prop) (profile : Profile) (base : Val) (s : Cpu) (n : Nat) where
  authority : Crypto.Baseline.Authority
  pc : s.rip = base
  mapping : Allocation (buffers s n) (frame s) (Fixed rom profile base s)
  image : LoadedImage rom profile base authority s
  enough : 2416 ≤ (s.regs.get .rsp).toNat
  stackAlign : (s.regs.get .rsp).toNat % 16 = 8
  link : X86.canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  header : (s.mem.readSize .q (s.regs.get .rdx)).toNat = n
  live : s.ms = none
  readable : ∀ p, (scope rom profile base s n).protected p → X86.canonical p = true ∧ authority.readable p
  writable : ∀ p, (scope rom profile base s n).exclusive p → X86.canonical p = true ∧ authority.writable p
  permissions : Crypto.HMACSHA256.X86_64.ScopedAuthority (scope rom profile base s n) authority

variable {profile : Profile} {base : Val} {s u : Cpu} {n : Nat} (c : Invocation rom profile base s n)

include c in
theorem Invocation.parent (fit : required ≤ n) : Parent s n :=
  ⟨c.enough,c.mapping.toValid,fit⟩

theorem count_listed (base : Val) (s : Cpu) : Fixed rom profile base s (countArea base) := by
  apply Or.inr
  apply Or.inl
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))

structure AtCall (c : Invocation rom profile base s n) (u : Cpu) : Prop where
  fit : required ≤ n
  fixed : SameImage rom profile base s u
  stack : u.regs.get .rsp = localStack s
  link : X86.canonical (u.mem.readSize .q (u.regs.get .rsp)) = true
  live : u.ms = none

namespace AtCall
variable {c : Invocation rom profile base s n} (h : AtCall c u)
include h

theorem parent : Parent s n := c.parent h.fit

theorem ready : (buffers s n).Ready := h.parent.ready

theorem count : u.mem.readSize .q (countAddress base) = 4096 := by
  have listed := count_listed (rom := rom) (profile := profile) base s
  rw [← c.image.count]
  rw [Crypto.X86_64.byteView_read64,Crypto.X86_64.byteView_read64]
  apply read64_eq_of_cells
  intro i
  have inside := caller_region_contains_offset _ (c.mapping.constantsValid _ listed) i.val i.isLt
  exact Crypto.Kzg.FrPow.X86_64.same_cell_of_read (h.fixed _ listed _ inside)

theorem room : 392 ≤ (u.regs.get .rsp).toNat := by
  have enough := c.enough
  rw [h.stack,localStack,BitVec.toNat_sub_of_le (by change 64 ≤ (s.regs.get .rsp).toNat;omega)]
  change 392 ≤ (s.regs.get .rsp).toNat - 64
  omega

theorem align : (u.regs.get .rsp).toNat % 16 = 8 := by
  have enough := c.enough
  have aligned := c.stackAlign
  rw [h.stack,localStack,BitVec.toNat_sub_of_le (by change 64 ≤ (s.regs.get .rsp).toNat;omega)]
  change ((s.regs.get .rsp).toNat - 64) % 16 = 8
  omega

theorem incoming_valid : (incoming u).Valid := by
  rw [nested_return h.stack]
  exact Crypto.HMACSHA256.regionSlice_valid _ _ _
    (Crypto.HMACSHA256.stackRegion_valid _ _ (Nat.le_trans (by decide : 64 ≤ 2416) c.enough))
    (by change 8 ≤ 64;decide)

theorem incoming_inside : ∀ p, (incoming u).Contains p → (localFrame s).Contains p := by
  rw [nested_return h.stack]
  exact Crypto.HMACSHA256.regionSlice_inside _ _ _
    (Crypto.HMACSHA256.stackRegion_valid _ _ (Nat.le_trans (by decide : 64 ≤ 2416) c.enough))
    (by change 8 ≤ 64;decide)

end AtCall

end Crypto.Kzg.ComputeCellsAndKzgProofs.X86_64
