import Proofs.BlsG1AddSelect.Inputs
import Proofs.BlsG1AddSelect.X86Image
import Proofs.BlsG1Add.X86StandardSelectorEntry

set_option autoImplicit false
set_option maxRecDepth 19000

namespace Crypto.BlsG1AddSelect.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.BlsG1Add (x86SelectInstructions)
open Crypto.BlsG1Add.Standard.X86_64 (selectorSaved selectorEnter selectorEntered SelectorEntry selector_entry
  selector_enter_code push_grants CanRead CanWrite wrapperEvents)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority savedBase pushedMemory frame_saved_outside)
open Crypto.Poly1305.X86_64 (callerEnter)
open Crypto.P256.ModAdd.X86_64 (DataGrants data_grants_append)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsFp12Conjugate (slice slice_inside slice_valid)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Keccak256 (byteLength)

def layout (s : Cpu) : Layout := ⟨s.regs.get .rdi,s.regs.get .rsi,s.regs.get .rdx+576#64,s.regs.get .rdx⟩
def stack (s : Cpu) : Region := ⟨s.regs.get .rsp-56#64,56⟩
def link (s : Cpu) : Region := ⟨s.regs.get .rsp,8⟩
def pool (base : Val) : Region := ⟨base-3544#64,48⟩
def code (base : Val) : Region := ⟨base,byteLength x86SelectInstructions⟩

def scopeAt (base : Val) (s : Cpu) : BorrowScope where
  shared p := (code base).Contains p ∨ (pool base).Contains p ∨ (link s).Contains p ∨
    (∃ side, (pointRegion ((layout s).input side)).Contains p)
  exclusive p := (layout s).workspace.Contains p ∨ (stack s).Contains p

structure Invocation (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  image : loaded x86SelectInstructions base cpu
  codeRights : CodeAuthority x86SelectInstructions base authority
  resources : Resources (layout cpu)
  codeValid : (code base).Valid
  poolValid : (pool base).Valid
  stackValid : (stack cpu).Valid
  linkValid : (link cpu).Valid
  stackInput : ∀ side, (stack cpu).Disjoint (pointRegion ((layout cpu).input side))
  stackOut : (stack cpu).Disjoint (pointRegion (layout cpu).out)
  stackPool : (stack cpu).Disjoint (pool base)
  stackCode : (stack cpu).Disjoint (code base)
  stackWork : (stack cpu).Disjoint (layout cpu).workspace
  stackLink : (stack cpu).Disjoint (link cpu)
  workPool : (layout cpu).workspace.Disjoint (pool base)
  workCode : (layout cpu).workspace.Disjoint (code base)
  workLink : (layout cpu).workspace.Disjoint (link cpu)
  outPool : (pointRegion (layout cpu).out).Disjoint (pool base)
  outCode : (pointRegion (layout cpu).out).Disjoint (code base)
  outLink : (pointRegion (layout cpu).out).Disjoint (link cpu)
  inputAlignment : ∀ side, ((layout cpu).input side).toNat % 8 = 0
  outAlignment : (layout cpu).out.toNat % 8 = 0
  workAlignment : (layout cpu).work.toNat % 8 = 0
  stackAlignment : (cpu.regs.get .rsp).toNat % 16 = 8
  returnCanonical : canonical (cpu.mem.readSize .q (link cpu).base) = true
  readInput : ∀ side, CanRead (pointRegion ((layout cpu).input side)) authority
  readHead : CanRead (layout cpu).workHead authority
  readEnd : CanRead (layout cpu).workEnd authority
  readPool : CanRead (pool base) authority
  readLink : CanRead (link cpu) authority
  readStack : CanRead (stack cpu) authority
  writeStack : CanWrite (stack cpu) authority
  writeInfinity : CanWrite (layout cpu).infinity authority
  writeOut : CanWrite (pointRegion (layout cpu).out) authority
  one : (readWords (byteView cpu.mem) (pool base).base).value = 2^384 % modulus
  permission : ScopedAuthority (scopeAt base cpu) authority
  workspace : Workspace (layout cpu) (byteView cpu.mem)

theorem saved_slice (s : Cpu) : selectorSaved s = slice (stack s) 8 48 := by
  unfold selectorSaved savedBase stack slice
  congr 1
  bv_omega

theorem saved_valid {base : Val} (c : Invocation base) : (selectorSaved c.cpu).Valid := by
  rw [saved_slice]
  exact slice_valid _ _ _ c.stackValid (by change 56 ≤ 56; decide) (by decide)

theorem saved_inside {base : Val} (c : Invocation base) (p : Val) (hit : (selectorSaved c.cpu).Contains p) :
    (stack c.cpu).Contains p := by
  rw [saved_slice] at hit
  exact slice_inside _ _ _ c.stackValid (by change 56 ≤ 56; decide) (by decide) _ hit

theorem entry_outside {base : Val} (c : Invocation base) (p : Val) (away : ¬(selectorSaved c.cpu).Contains p) :
    (selectorEntered c.cpu).mem.read p = c.cpu.mem.read p := by
  rw [(selector_entry c.cpu c.live).memory,← Crypto.HMACSHA256.X86_64.frame_saved_memory .entry c.cpu]
  exact frame_saved_outside .entry c.cpu p (caller_outside_delta _ (saved_valid c) p away)

private theorem entry_grants {base : Val} (c : Invocation base) : DataGrants c.authority selectorEnter c.cpu := by
  rw [selectorEnter,data_grants_append,callerEnter,data_grants_append]
  refine ⟨⟨push_grants _ _ _ c.live ?_,⟨⟨[],rfl,by simp⟩,trivial⟩⟩,?_⟩
  · intro i hi j hj _
    dsimp
    have slots : Crypto.HMACSHA256.X86_64.saveSlots.length = 6 := rfl
    have address : c.cpu.regs.get .rsp-BitVec.ofNat 64 (i+8)+BitVec.ofNat 64 j =
        (stack c.cpu).base+BitVec.ofNat 64 (48-i+j) := by
      unfold stack
      have delta : (56 : Nat) + j = i+8 + (48-i+j) := by omega
      have bv := congrArg (BitVec.ofNat 64) delta
      simp only [BitVec.ofNat_add] at bv
      bv_omega
    rw [address]
    exact c.writeStack _ (caller_region_contains_offset _ c.stackValid _ (by change _ < 56; omega))
  · exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

theorem entry_path {base : Val} (c : Invocation base) :
    LinkedReplay (family base) c.authority c.cpu (wrapperEvents selectorEnter c.cpu) (selectorEntered c.cpu) := by
  obtain ⟨_,path,_,rfl⟩ := selector_replay selector_enter_code (by simpa using c.pc) c.image c.codeRights
    (entry_grants c) (selector_entry c.cpu c.live).live
  exact path

end Crypto.BlsG1AddSelect.X86_64
