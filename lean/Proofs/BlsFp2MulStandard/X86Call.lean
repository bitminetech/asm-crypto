import Proofs.BlsFp2MulStandard.X86Clipped
import Proofs.BlsFp2MulStandard.X86Fragments
import Proofs.BlsFp2Mul.X86ScalarRegisters

namespace Crypto.BlsFp2MulStandard.X86_64

open Crypto.BlsFp2SquareStandard.X86_64 (wrapper_observation)
open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.AES128CTR.X86_64 (observations)
open Crypto.P256.ModAdd.X86_64 (DataGrants)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset)

def operationImage (sha : Bool) : Operation → ImageId
  | .add => .add
  | .subtract => .sub
  | .multiply => if sha then .adx else .mul

theorem callee_image (sha : Bool) (site : Site) (s : Cpu) :
    callee sha site s.rip = imageAddress sha s.rip (operationImage sha site.op) := by cases sha <;> cases site <;> rfl

def nestedLink (s : Cpu) : Region := slice (stackRegion s) 56 8

theorem nested_offset (s : Cpu) : (layout s).work - 8#64 = (nestedLink s).base := by
  change s.regs.get .rsp - 248#64 - 8#64 = s.regs.get .rsp - 312#64 + 56#64
  bv_omega

theorem nested_valid {sha : Bool} {base : Val} (c : Invocation sha base) : (nestedLink c.cpu).Valid :=
  slice_valid _ _ _ c.stackValid (by change _ ≤ 312; decide) (by decide)

theorem nested_stack {sha : Bool} {base : Val} (c : Invocation sha base) (p : Val) :
    (nestedLink c.cpu).Contains p → (stackRegion c.cpu).Contains p :=
  slice_inside _ _ _ c.stackValid (by change _ ≤ 312; decide) (by decide) p

def actualEntry (sha : Bool) (site : Site) (start curr : Cpu) :=
  entered sha site start.rip (prepared site curr)

structure CallReady (sha : Bool) (site : Site) (start curr : Cpu) : Prop where
  callee : (actualEntry sha site start curr).rip = imageAddress sha start.rip (operationImage sha site.op)
  link : (actualEntry sha site start curr).mem.readSize .q ((actualEntry sha site start curr).regs.get .rsp) =
    resume site start.rip
  stack : (actualEntry sha site start curr).regs.get .rsp = curr.regs.get .rsp - 8#64
  destination : (actualEntry sha site start curr).regs.get .rdx = resolve curr site.arguments.result
  left : (actualEntry sha site start curr).regs.get .rdi = resolve curr site.arguments.left
  right : (actualEntry sha site start curr).regs.get .rsi = resolve curr site.arguments.right
  outSaved : (actualEntry sha site start curr).regs.get .rbx = curr.regs.get .rbx
  inSaved : (actualEntry sha site start curr).regs.get .rbp = curr.regs.get .rbp
  rightSaved : (actualEntry sha site start curr).regs.get .r12 = curr.regs.get .r12
  memory : (actualEntry sha site start curr).mem = curr.mem.writeSize .q (curr.regs.get .rsp - 8#64)
    (resume site start.rip)
  live : (actualEntry sha site start curr).ms = none

theorem args_pc (site : Site) (start curr : Cpu) (live : curr.ms = none)
    (sitePC : curr.rip = start.rip + BitVec.ofNat 64 (prepareOffset site)) :
    (prepared site curr).rip = start.rip + BitVec.ofNat 64 site.x86Offset := by
  rw [(prepare site curr live).pc, sitePC, BitVec.add_assoc]
  cases site <;> rfl

theorem args_grants (a : Authority) (site : Site) (s : Cpu) : DataGrants a (arguments site) s := by
  cases site <;> exact ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩⟩

theorem prepare_call (sha : Bool) (site : Site) (start curr : Cpu) (live : curr.ms = none) :
    CallReady sha site start curr := by
  have h := prepare site curr live
  refine ⟨callee_image sha site start, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ((prepared site curr).mem.writeSize .q ((prepared site curr).regs.get .rsp - 8#64)
      (resume site start.rip)).readSize .q ((prepared site curr).regs.get .rsp - 8#64) = _
    exact readSize_writeSize_q _ _ _
  · simp [actualEntry, entered, Regs.get_set_same, h.sp]
  · simpa [actualEntry, entered, Regs.get_set_ne] using h.result
  · simpa [actualEntry, entered, Regs.get_set_ne] using h.left
  · simpa [actualEntry, entered, Regs.get_set_ne] using h.right
  · simpa [actualEntry, entered, Regs.get_set_ne] using h.resultSaved
  · simpa [actualEntry, entered, Regs.get_set_ne] using h.leftSaved
  · simpa [actualEntry, entered, Regs.get_set_ne] using h.rightSaved
  · simp [actualEntry, entered, h.mem, h.sp]
  · exact h.live

theorem enter_prepared {sha : Bool} {base : Val} (c : Invocation sha base) {curr : Cpu} (site : Site)
    (places : Placed sha c.cpu curr c.authority) (ptrs : Pointers c.cpu curr)
    (sitePC : curr.rip = c.cpu.rip + BitVec.ofNat 64 (prepareOffset site)) (live : curr.ms = none) :
    Path sha c.cpu c.authority curr (observations (arguments site) curr ++ [callEvent sha site (prepared site curr)])
      (actualEntry sha site c.cpu curr) ∧ CallReady sha site c.cpu curr := by
  let args := prepared site curr
  have prep := prepare site curr live
  obtain ⟨_, replay, phase⟩ := wrapper_fragment places (argument_fragments sha site).1 sitePC
    (args_grants c.authority site curr) rfl prep.live
  have write (i : Nat) (fit : i < 8) :
      canonical (args.regs.get .rsp - 8#64 + BitVec.ofNat 64 i) = true ∧
      c.authority.writable (args.regs.get .rsp - 8#64 + BitVec.ofNat 64 i) := by
    rw [prep.sp, ptrs.scratch, nested_offset]
    exact c.writeStack _ (nested_stack c _ (caller_region_contains_offset _ (nested_valid c) _ fit))
  have branch := enter_site site (phase.keeps_placed places) (args_pc site c.cpu curr live sitePC)
    prep.live (c.calleeCanonical site) write
  rw [wrapper_observation replay (argument_fragments sha site).2] at phase
  exact ⟨phase.append branch, prepare_call sha site c.cpu curr live⟩

end Crypto.BlsFp2MulStandard.X86_64
