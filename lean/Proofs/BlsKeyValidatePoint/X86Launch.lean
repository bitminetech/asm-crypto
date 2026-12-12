import Proofs.BlsKeyValidatePoint.X86Capture
import Proofs.BlsKeyValidatePoint.X86Stack
import Proofs.BlsKeyValidatePoint.X86Route

set_option maxRecDepth 22000
set_option maxHeartbeats 7000000

namespace Crypto.BlsKeyValidatePoint.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64 (DataByte Event)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority observations replay_observes)
open Crypto.BlsG1Uncompress.X86_64 (DataGrants)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.ChaCha20.X86_64 (execute)

def workStack (s : Cpu) : Region := ⟨(fullStack s).base, 2504⟩
def pointSlot (s : Cpu) : Region := ⟨s.regs.get .rsp - 216#64, 144⟩
def flagSlot (s : Cpu) : Region := ⟨s.regs.get .rsp - 216#64 + 144#64, 8⟩

structure WrapperResources (adx : Bool) (base : Val) (rights : Authority) (s : Cpu) : Prop where
  pc : s.rip = base
  live : s.ms = none
  code : CodeAuthority (bytes adx) base rights
  loaded : loaded (bytes adx) base s
  space : 2504 ≤ (s.regs.get .rsp).toNat
  extent : (fullStack s).Valid
  read : ∀ p, (fullStack s).Contains p → canonical p = true ∧ rights.readable p
  write : ∀ p, (workStack s).Contains p → canonical p = true ∧ rights.writable p
  parser : canonical (parserBase base) = true
  subgroup : canonical (subgroupBase base) = true
  reject : canonical (base + 414#64) = true

theorem writable_valid {s : Cpu} (valid : (fullStack s).Valid) : (workStack s).Valid := by
  change (fullStack s).base.toNat + 2504 ≤ 2^64
  have h := valid
  change (fullStack s).base.toNat + 2512 ≤ 2^64 at h
  omega

private theorem capture_access {adx base rights s} (res : WrapperResources adx base rights s) :
    DataGrants rights capture s := by
  apply capture_grants _ s res.live
  intro i fits p hit
  obtain ⟨j, bound, rfl⟩ := hit
  change j < 8 at bound
  have address : s.regs.get .rsp - BitVec.ofNat 64 (8 * (i + 1)) + BitVec.ofNat 64 j =
      (workStack s).base + BitVec.ofNat 64 (2504 - 8 * (i + 1) + j) := by
    change _ = s.regs.get .rsp - 2504#64 + _
    have count : 2504 - 8 * (i + 1) + 8 * (i + 1) = 2504 := by omega
    have offset := congrArg (BitVec.ofNat 64) count
    rw [BitVec.ofNat_add] at offset ⊢
    bv_omega
  dsimp only
  rw [address]
  exact res.write _ (caller_region_contains_offset (workStack s) (writable_valid res.extent)
    (2504 - 8 * (i + 1) + j) (by change _ < 2504; omega))

theorem child_call_access {adx base rights s} (res : WrapperResources adx base rights s)
    (site : CallSite) {t : Cpu} (here : t.rip = base + BitVec.ofNat 64 site.offset)
    (position : t.regs.get .rsp = s.regs.get .rsp - 216#64) :
    PermittedAccesses rights t site.instruction [⟨true, t.regs.get .rsp - 8#64, 8⟩] := by
  constructor
  · rintro _ ⟨i, bound, rfl⟩
    rw [here, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply res.code.code
    cases site <;> change i < 5 at bound <;> cases adx <;> change _ < 437 <;> simp only [CallSite.offset] <;> omega
  · intro a member p held
    obtain rfl := List.mem_singleton.mp member
    obtain ⟨j, bound, rfl⟩ := held
    have place : t.regs.get .rsp - 8#64 + BitVec.ofNat 64 j =
        (workStack s).base + BitVec.ofNat 64 (2280 + j) := by
      change _ = s.regs.get .rsp - 2504#64 + _
      rw [position, BitVec.ofNat_add]
      bv_omega
    change j < 8 at bound
    dsimp only
    rw [place]
    exact res.write _ (caller_region_contains_offset (workStack s) (writable_valid res.extent)
      (2280 + j) (by change _ < 2504; omega))

structure ParserEntered (base : Val) (s u : Cpu) : Prop where
  pc : u.rip = parserBase base
  live : u.ms = none
  stack : u.regs.get .rsp = s.regs.get .rsp - 224#64
  input : u.regs.get .rdi = s.regs.get .rdi
  scratch : u.regs.get .rsi = (pointSlot s).base
  savedOutput : u.regs.get .rbp = s.regs.get .rsi
  memory : u.mem = (Crypto.HMACSHA256.X86_64.pushedMemory s 6).writeSize .q
    (s.regs.get .rsp - 224#64) (CallSite.parser.link base)

def parserEntryEvents (base sp : Val) : List Event :=
  captureEvents base sp ++ [(base + 27#64, CallSite.parser.instruction, [⟨true, sp - 224#64, 8⟩])]

theorem launch_parser {adx base rights s} (res : WrapperResources adx base rights s) :
    ∃ u, LinkedReplay (family adx base) rights s (parserEntryEvents base (s.regs.get .rsp)) u ∧
      ParserEntered base s u := by
  let ready := execute capture s
  have cap := capture_effect s res.live
  have front := capture_path res.pc res.loaded res.code res.live (capture_access res)
  have atCall : ready.rip = base + BitVec.ofNat 64 CallSite.parser.offset := by rw [cap.pc, res.pc]; rfl
  have child := call_effect .parser atCall cap.live res.parser
  have call := call_path .parser atCall cap.live
    (front.keeps_code ⟨res.code.code, res.code.separate⟩ res.loaded)
    (child_call_access res .parser atCall cap.stack)
  have combined := front.append call
  have push : ready.regs.get .rsp - 8#64 = s.regs.get .rsp - 224#64 := by rw [cap.stack]; bv_omega
  rw [atCall, push] at combined
  refine ⟨_, combined, ⟨child.pc, child.live, child.stack.trans push, ?_, ?_, ?_, ?_⟩⟩
  · simpa (config := {decide := true}) [child.registers, Regs.get_set_ne] using cap.input
  · simp (config := {decide := true}) [child.registers, Regs.get_set_ne, pointSlot, cap.scratch, cap.stack]
    exact cap.scratch.trans cap.stack
  · simpa (config := {decide := true}) [child.registers, Regs.get_set_ne] using cap.outputSaved
  · rw [child.memory, cap.memory, push]

end Crypto.BlsKeyValidatePoint.X86_64
