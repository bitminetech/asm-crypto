import Proofs.KzgDomain.X86First
import Proofs.KzgFrInverse.X86MemoryBridge

set_option autoImplicit false

namespace Crypto.Kzg.Domain.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrInverse.X86_64 (framed framed_reg framed_stack)
open Crypto.Kzg.RootsOfUnity.X86_64 (Wrapper linkArea stackArea tableArea restrict restrict_scoped)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.X86_64.Linked (LinkedReplay)

theorem Invocation.root_entry_exact {base : Val} {s : Cpu} (c : Invocation base s) :
    rootEntry s = {(rootsReady s) with
      rip := rootsBase base
      regs := (rootsReady s).regs.set .rsp (childStack s)
      mem := (rootsReady s).mem.writeSize .q (childStack s) (base + 27#64)} := by
  have address : (rootsReady s).regs.get .rsp - 8#64 = childStack s := by
    rw [ready_stack, childStack, BitVec.sub_sub]
    rfl
  have site : (rootsReady s).rip = base + 22#64 := congrArg (· + 22#64) c.pc
  have live := (ready_live s).trans c.live
  rw [rootEntry, roots_call_effect base _ site live c.roots_target, address]

theorem Invocation.root_entry_stack {base : Val} {s : Cpu} (c : Invocation base s) :
    (rootEntry s).regs.get .rsp = childStack s := by
  rw [c.root_entry_exact]
  change ((rootsReady s).regs.set .rsp (childStack s)).get .rsp = childStack s
  exact Regs.get_set_same _ _ _

theorem Invocation.root_entry_rdi {base : Val} {s : Cpu} (c : Invocation base s) :
    (rootEntry s).regs.get .rdi = s.regs.get .rdi := by
  rw [c.root_entry_exact]
  change ((((framed s).regs.set .rbx (s.regs.get .rdi)).set .rsi 4096#64).set .rsp (childStack s)).get .rdi = _
  rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ GPR.rdi), Regs.get_set_ne _ _ _ _ (by decide : GPR.rsi ≠ GPR.rdi),
    Regs.get_set_ne _ _ _ _ (by decide : GPR.rbx ≠ GPR.rdi), framed_reg s _ (by decide)]

theorem Invocation.root_entry_rsi {base : Val} {s : Cpu} (c : Invocation base s) :
    (rootEntry s).regs.get .rsi = 4096#64 := by
  rw [c.root_entry_exact]
  change ((((framed s).regs.set .rbx (s.regs.get .rdi)).set .rsi 4096#64).set .rsp (childStack s)).get .rsi = _
  rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ GPR.rsi), Regs.get_set_same]

theorem Invocation.root_entry_link {base : Val} {s : Cpu} (c : Invocation base s) :
    (rootEntry s).mem.readSize .q ((rootEntry s).regs.get .rsp) = base + 27#64 := by
  rw [c.root_entry_stack, c.root_entry_exact]
  change ((rootsReady s).mem.writeSize .q (childStack s) (base + 27#64)).readSize .q (childStack s) = _
  exact X86.readSize_writeSize_q _ _ _

def rootScope (base : Val) (s : Cpu) := Crypto.Kzg.RootsOfUnity.X86_64.scope (rootsBase base) (rootEntry s) 4096

theorem Invocation.root_table {base : Val} {s : Cpu} (c : Invocation base s) : tableArea (rootEntry s) 4096 = table s := by
  unfold tableArea table
  rw [c.root_entry_rdi]

theorem Invocation.root_link_area {base : Val} {s : Cpu} (c : Invocation base s) : linkArea (rootEntry s) = childLink s := by
  unfold linkArea
  rw [c.root_entry_stack]
  have eq := child_link_base s
  change (⟨childStack s, 8⟩ : Region) = ⟨(childLink s).base, 8⟩
  rw [eq]

theorem Invocation.root_regions {base : Val} {s : Cpu} (c : Invocation base s) :
    Crypto.Kzg.RootsOfUnity.X86_64.fixedRegions (rootsBase base) (rootEntry s) =
    childLink s :: (Crypto.Kzg.RootsOfUnity.X86_64.fixedRegions (rootsBase base) (rootsReferenceCpu s)).drop 1 := by
  unfold Crypto.Kzg.RootsOfUnity.X86_64.fixedRegions
  rw [c.root_link_area]
  rfl

theorem Invocation.root_fixed_list {base : Val} {s : Cpu} (c : Invocation base s) {r : Region}
    (hit : r ∈ Crypto.Kzg.RootsOfUnity.X86_64.fixedRegions (rootsBase base) (rootEntry s)) :
    r = childLink s ∨ r ∈ fixedRegions base s := by
  rw [c.root_regions] at hit
  rcases List.mem_cons.mp hit with same | listed
  · exact .inl same
  · exact .inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ listed)))

theorem Invocation.root_exclusive {base : Val} {s : Cpu} (c : Invocation base s) :
    ∀ p, (rootScope base s).exclusive p → (scope base s).exclusive p := by
  rintro p (stack | output)
  · exact .inl (c.roots_stack_in_frame c.root_entry_stack p stack)
  · exact .inr (c.root_table ▸ output)

theorem Invocation.root_protected {base : Val} {s : Cpu} (c : Invocation base s) :
    ∀ p, (rootScope base s).protected p → (scope base s).protected p := by
  rintro p (⟨region, listed, inside⟩ | exclusive)
  · rcases c.root_fixed_list listed with rfl | fixed
    · exact .inr (.inl (c.link_in_frame p inside))
    · exact .inl ⟨_, fixed, inside⟩
  · exact .inr (c.root_exclusive p exclusive)

theorem Invocation.root_fixed_bytes {base : Val} {s : Cpu} (c : Invocation base s) {r : Region}
    (fixed : r ∈ fixedRegions base s) :
    ∀ p, r.Contains p → (rootEntry s).mem.read p = s.mem.read p := by
  intro p inside
  apply c.first.keeps_unwritable
  intro writes
  rcases c.permissions.write p writes with frame | table
  · exact c.frameFixed r fixed p ⟨frame, inside⟩
  · exact c.tableFixed r fixed p ⟨table, inside⟩

def narrow {parent child : BorrowScope} (env : Crypto.X86_64.Environment parent)
    (protected_subset : ∀ p, child.protected p → parent.protected p)
    (exclusive_subset : ∀ p, child.exclusive p → parent.exclusive p) : Crypto.X86_64.Environment child := by
  refine ⟨env.memory, env.event, ?_, ?_⟩
  · exact fun tick s p hit => env.keeps tick s p (protected_subset p hit)
  · intro tick s
    have grants := env.permitted tick s
    exact ⟨fun p h => grants.1 p (exclusive_subset p h), fun p h => grants.2.1 p (protected_subset p h),
      fun p h => grants.2.2.1 p (protected_subset p h), fun p h => grants.2.2.2 p (protected_subset p h)⟩

end Crypto.Kzg.Domain.X86_64
