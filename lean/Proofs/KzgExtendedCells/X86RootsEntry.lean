import Proofs.KzgExtendedCells.X86PadRun

set_option autoImplicit false

namespace Crypto.Kzg.ExtendedCells.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrInverse.X86_64 (framed framed_stack)
open Crypto.Kzg.RootsOfUnity.Qualified.X86_64 (Wrapper linkArea stackArea tableArea orderArea restrict restrict_scoped)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.X86_64.Linked (LinkedReplay)


variable {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s)
section
include c
theorem Invocation.root_entry_stack : (rootEntry base s).regs.get .rsp = childStack s := by
  simp only [rootEntry,rootsEntry,Regs.get_set_same,c.pad.stack,BitVec.sub_sub]
  rfl

theorem Invocation.root_entry_rdi : (rootEntry base s).regs.get .rdi = inputAddress base x86RootsOrderDelta := by
  simp (config := {decide := true}) [rootEntry,rootsEntry,rootsReady,Regs.get_set_ne]

theorem Invocation.root_entry_rsi : (rootEntry base s).regs.get .rsi = s.regs.get .rdx := by
  simp (config := {decide := true}) [rootEntry,rootsEntry,rootsReady,Regs.get_set_ne,c.pad.copies.roots]

theorem Invocation.root_entry_link :
    (rootEntry base s).mem.readSize .q ((rootEntry base s).regs.get .rsp) = base + 70#64 := by
  simp only [rootEntry,rootsEntry,Regs.get_set_same,X86.readSize_writeSize_q]
end

def rootScope (base : Val) (s : Cpu) := Crypto.Kzg.RootsOfUnity.Qualified.X86_64.scope (rootsBase base) (rootEntry base s) 8192

theorem Invocation.root_table {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s) : tableArea (rootEntry base s) 8192 = table s := by
  unfold tableArea table
  rw [c.root_entry_rsi]

theorem Invocation.root_link_area {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s) : linkArea (rootEntry base s) = childLink s := by
  unfold linkArea
  rw [c.root_entry_stack]
  have eq := child_link_base s
  change (⟨childStack s, 8⟩ : Region) = ⟨(childLink s).base, 8⟩
  rw [eq]

theorem Invocation.root_regions {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s) :
    Crypto.Kzg.RootsOfUnity.Qualified.X86_64.fixedRegions (rootsBase base) (rootEntry base s) =
    childLink s :: (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.fixedRegions (rootsBase base) (rootsReferenceCpu base s)).drop 1 := by
  unfold Crypto.Kzg.RootsOfUnity.Qualified.X86_64.fixedRegions
  have order : orderArea (rootEntry base s) = orderArea (rootsReferenceCpu base s) := by
    unfold orderArea
    rw [c.root_entry_rdi]
    rfl
  rw [c.root_link_area, order]
  rfl

theorem Invocation.root_fixed_list {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s) {r : Region}
    (hit : r ∈ Crypto.Kzg.RootsOfUnity.Qualified.X86_64.fixedRegions (rootsBase base) (rootEntry base s)) :
    r = childLink s ∨ r ∈ fixedRegions profile base s := by
  rw [c.root_regions] at hit
  rcases List.mem_cons.mp hit with same | listed
  · exact .inl same
  · exact .inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ listed)))))))

theorem Invocation.root_exclusive {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s) :
    ∀ p, (rootScope base s).exclusive p → (scope profile base s).exclusive p := by
  rintro p (stack | output)
  · exact .inl (c.roots_stack_in_frame c.root_entry_stack p stack)
  · exact .inr (.inl (c.root_table ▸ output))

theorem Invocation.root_protected {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s) :
    ∀ p, (rootScope base s).protected p → (scope profile base s).protected p := by
  rintro p (⟨region, listed, inside⟩ | exclusive)
  · rcases c.root_fixed_list listed with rfl | fixed
    · exact .inr (.inl (c.link_in_frame p inside))
    · exact .inl ⟨_, fixed, inside⟩
  · exact .inr (c.root_exclusive p exclusive)

theorem Invocation.root_fixed_bytes {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s) {r : Region}
    (fixed : r ∈ fixedRegions profile base s) :
    ∀ p, r.Contains p → (rootEntry base s).mem.read p = s.mem.read p := by
  intro p inside
  apply c.to_roots.keeps_unwritable
  intro writes
  rcases c.permissions.write p writes with frame | table | data | output
  · exact c.frameFixed r fixed p ⟨frame, inside⟩
  · exact c.tableFixed r fixed p ⟨table, inside⟩
  · exact c.polyFixed r fixed p ⟨data, inside⟩
  · exact c.outputFixed r fixed p ⟨output,inside⟩

def narrow {parent child : BorrowScope} (env : Crypto.X86_64.Environment parent)
    (protected_subset : ∀ p, child.protected p → parent.protected p)
    (exclusive_subset : ∀ p, child.exclusive p → parent.exclusive p) : Crypto.X86_64.Environment child := by
  refine ⟨env.memory, env.event, ?_, ?_⟩
  · exact fun tick s p hit => env.keeps tick s p (protected_subset p hit)
  · intro tick s
    have grants := env.permitted tick s
    exact ⟨fun p h => grants.1 p (exclusive_subset p h), fun p h => grants.2.1 p (protected_subset p h),
      fun p h => grants.2.2.1 p (protected_subset p h), fun p h => grants.2.2.2 p (protected_subset p h)⟩

end Crypto.Kzg.ExtendedCells.X86_64
