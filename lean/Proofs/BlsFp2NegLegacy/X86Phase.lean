import Proofs.BlsFp2NegLegacy.Memory
import Proofs.BlsFp2NegLegacy.X86Prepare
import Proofs.BlsFp2NegStandard.X86Serial
import Proofs.BlsFp12Conjugate.Fp6Memory

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
namespace Crypto.BlsFp2NegLegacy.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp2Neg.X86_64 (argOffset)
open Crypto.BlsFpNeg (modulusWords modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpNeg.X86_64.Standard (entry_serial memoryWords fullCode)
open Crypto.BlsFp2NegStandard.X86_64 (mem_layout callee_keeps)
open Crypto.BlsFp12Conjugate (copiedRegion words_agree)
open Crypto.ARM64.Imported (write64_cells_outside caller_outside_delta caller_region_contains_offset)

def delta (adx : Bool) := if adx then x86ShaReferenceDelta else x86ReferenceDelta
def site (high : Bool) : Int := if high then 224 else 119
def callee (adx : Bool) (base : Val) := base + BitVec.ofInt 64 (delta adx)
def resume (high : Bool) (base : Val) := base + (if high then 229#64 else 124#64)
def pool (adx : Bool) (base : Val) :=
  callee adx base + BitVec.ofNat 64 Crypto.BlsFpNeg.StandardImage.x86ModulusOffset
def result (high : Bool) (s : Cpu) := s.regs.get .rbx + argOffset high
def link (s : Cpu) : Region := ⟨s.regs.get .rsp - 8#64, 8⟩
def prepared (high : Bool) (s : Cpu) := execute (prepare high) s
def invoke (adx high : Bool) (s : Cpu) := step (call (delta adx) (site high)) (prepared high s)
def returned (adx high : Bool) (s : Cpu) := execute fullCode (invoke adx high s)

structure Preconditions (adx high : Bool) (base other : Val) (s : Cpu) : Prop where
  live : s.ms = none
  pc : s.rip = base + (if high then 124#64 else 20#64)
  target : canonical (callee adx base) = true
  back : canonical (resume high base) = true
  scratch : (copiedRegion (s.regs.get .rsp) 6).Valid
  input : (copiedRegion (operand high s) 6).Valid
  otherValid : (Region.mk other 48).Valid
  poolValid : (Region.mk (pool adx base) 48).Valid
  linkValid : (link s).Valid
  separate : (copiedRegion (s.regs.get .rsp) 6).Disjoint (copiedRegion (operand high s) 6)
  scratchOther : (copiedRegion (s.regs.get .rsp) 6).Disjoint (Region.mk other 48)
  scratchPool : (copiedRegion (s.regs.get .rsp) 6).Disjoint (Region.mk (pool adx base) 48)
  linkOther : (link s).Disjoint (Region.mk other 48)
  linkScratch : (link s).Disjoint (copiedRegion (s.regs.get .rsp) 6)
  linkPool : (link s).Disjoint (Region.mk (pool adx base) 48)
  linkResult : (link s).Disjoint (Region.mk (result high s) 48)
  output : (Region.mk (result high s) 48).Valid
  constant : readWords (byteView s.mem) (pool adx base) = modulusWords
  bound : (readWords (byteView s.mem) (operand high s)).value < modulus

theorem phase_effect (adx high : Bool) (base other : Val) (s : Cpu)
    (h : Preconditions adx high base other s) :
    let t := returned adx high s
    Phase (byteView s.mem) (byteView (invoke adx high s).mem) (byteView t.mem)
      (s.regs.get .rsp) (operand high s) (result high s) other ∧
    t.ms = none ∧ t.rip = resume high base ∧ t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .rbx = s.regs.get .rbx ∧ t.regs.get .rbp = s.regs.get .rbp ∧
    (invoke adx high s).mem =
      (prepared high s).mem.writeSize .q (link s).base (resume high base) := by
  let u := prepared high s
  let t := invoke adx high s
  have prep : Prepared high s u := prepare_effect high s h.live h.scratch h.input h.separate
  have cursor : u.rip + 5#64 = resume high base := by
    rw [prep.pc, h.pc, BitVec.add_assoc, BitVec.add_assoc]
    cases high <;> rfl
  have dest : u.rip + 5#64 + BitVec.ofInt 64 (delta adx - site high - 5) = callee adx base := by
    rw [cursor, resume, BitVec.add_assoc]
    cases adx <;> cases high <;> rfl
  have target : canonical (u.rip + 5#64 + BitVec.ofInt 64 (delta adx - site high - 5)) = true :=
    dest ▸ h.target
  have transfer : t =
      {u with regs := u.regs.set .rsp (link s).base,
              mem := u.mem.writeSize .q (link s).base (resume high base), rip := callee adx base} := by
    change step (call (delta adx) (site high)) u = _
    rw [call, step_call_rel _ prep.live target, dest, cursor, prep.stack]
    rfl
  have stack : t.regs.get .rsp = (link s).base := by rw [transfer]; simp only [Regs.get_set_same]
  have input : t.regs.get .rdi = s.regs.get .rsp := by
    rw [transfer]; simp (config := {decide := true}) [Regs.get_set_ne, prep.input]
  have dst : t.regs.get .rsi = result high s := by
    rw [transfer]; simp (config := {decide := true}) [Regs.get_set_ne, prep.output, result]
  have live : t.ms = none := by rw [transfer]; exact prep.live
  have pc : t.rip = callee adx base := by rw [transfer]
  have back : t.mem.readSize .q (t.regs.get .rsp) = resume high base := by
    rw [stack, transfer]; exact readSize_writeSize_q _ _ _
  have keep (p : Val) (valid : (Region.mk p 48).Valid) (away : (link s).Disjoint (Region.mk p 48)) :
      readWords (byteView t.mem) p = readWords (byteView u.mem) p := by
    rw [transfer]
    apply words_agree _ _ valid
    intro addr inside
    rw [byteView_write64]
    exact write64_cells_outside _ _ _ _ (caller_outside_delta _ h.linkValid addr
      (fun hit => away addr ⟨hit, inside⟩))
  have read : readWords (byteView t.mem) (s.regs.get .rsp) =
      readWords (byteView s.mem) (operand high s) := by
    rw [keep _ h.scratch h.linkScratch, prep.memory, read_copy]
  have valid : (memoryWords t (t.regs.get .rdi)).value < modulus := by
    rw [mem_layout, input, read]
    exact h.bound
  have table : memoryWords t (t.rip + BitVec.ofNat 64 Crypto.BlsFpNeg.StandardImage.x86ModulusOffset) =
      modulusWords := by
    rw [mem_layout, pc]
    change readWords (byteView t.mem) (pool adx base) = _
    rw [keep _ h.poolValid h.linkPool, prep.memory, copy_preserves _ _ _ _ h.scratch h.poolValid
      h.scratchPool, h.constant]
  have fact := entry_serial t live table valid (by rw [back]; exact h.back) (by
    rw [stack, dst]
    intro i
    exact caller_outside_delta _ h.output _ (fun hit => h.linkResult _
      ⟨caller_region_contains_offset _ h.linkValid _ i.isLt, hit⟩))
  refine ⟨⟨read, ?_, ?_⟩, fact.2.1, fact.2.2.1.trans back, ?_, ?_, ?_, congrArg Cpu.mem transfer⟩
  · change readWords (byteView t.mem) other = _
    rw [keep _ h.otherValid h.linkOther, prep.memory, copy_preserves _ _ _ _ h.scratch
      h.otherValid h.scratchOther]
  · unfold returned
    rw [fact.1, dst, input, mem_layout]
    rfl
  · exact fact.2.2.2.1.trans (by rw [stack]; exact BitVec.sub_add_cancel _ _)
  · apply (callee_keeps t live .rbx (.inl rfl)).trans
    rw [transfer]; simp (config := {decide := true}) [Regs.get_set_ne, prep.savedResult]
  · apply (callee_keeps t live .rbp (.inr rfl)).trans
    rw [transfer]; simp (config := {decide := true}) [Regs.get_set_ne, prep.savedInput]

#print axioms phase_effect
end Crypto.BlsFp2NegLegacy.X86_64
