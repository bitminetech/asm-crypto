import Proofs.AES128GCMAD.X86ReadTag
import Proofs.AES128GCMAD.X86GuardNative

namespace Crypto.AES128GCMAD.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.HMACSHA256.X86_64 (staticEvents)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.AES128GCMAE.X86_64 (wrapperPC wrapper_pc_plus wrapperStack blockAt)
open Crypto.AES128GCMAD.ARM64 (suppliedAddress)
open Crypto.Reference (gcmTagMatches aes128Expand gcmBlockValue)

def matched {base : Val} (call : Invocation base) : Prop :=
  gcmTagMatches (aes128Expand call.key) call.iv call.sealed.bytes call.associated.bytes

instance {base : Val} (call : Invocation base) : Decidable (matched call) :=
  inferInstanceAs (Decidable (gcmTagMatches (aes128Expand call.key) call.iv call.sealed.bytes call.associated.bytes))

structure AfterTag {base : Val} (call : Invocation base) (out : Cpu) : Prop where
  pc : out.rip = wrapperPC base (if matched call then 0x1ea else exitOffset)
  status : out.regs.get .rax = 3#64
  input : out.regs.get .rcx = call.cpu.regs.get .rdx + BitVec.ofNat 64 call.sealed.offset
  state : HashState call out (authenticationValue call)

attribute [local irreducible] execute tagDifference

set_option maxRecDepth 11500 in
set_option maxHeartbeats 1400000 in
theorem test_tag {base : Val} (call : Invocation base) {source s : Cpu} {prior : List Event}
    (start : LinkedReplay (family base) call.authority call.cpu prior s)
    (tag : TagReady call source s) (hasTag : 16 ≤ call.sealed.bytes.size) :
    let out := execute (tagDifference ++ [tagBranch]) s
    LinkedReplay (family base) call.authority s
      (staticEvents (wrapperPC base 0x1cf) (tagDifference ++ [tagBranch])
        (tagCheckAccesses (call.cpu.regs.get .rdx) (suppliedAddress (call.cpu.regs.get .rdx) call.sealed))) out ∧
      AfterTag call out := by
  let out := execute (tagDifference ++ [tagBranch]) s
  have exit : canonical (s.rip + 76#64) = true := by rw [tag.pc, wrapper_pc_plus]; exact exit_canonical call
  obtain ⟨pc, live, memory, status, stack, input⟩ := tag_gate_effect s tag.state.live exit
  have result : out = step tagBranch (execute tagDifference s) := by
    change execute (tagDifference ++ [tagBranch]) s = _
    rw [execute_append]
    simp only [execute, List.foldl_cons, List.foldl_nil]
  have active : out.ms = none := by rw [result]; exact live
  have replay := wrapper_fragment checked_fragments.2.2.2.2.2.2.2.2.2.2.1 tag.pc
    ((call.images.kept call.imagesAllowed start) .wrapper) (call.imagesAllowed .wrapper)
    (tag_check_grants call start tag.state hasTag) active
  rw [tag_check_trace s tag.state.live, tag.pc, tag.state.work.arguments.sealed, tag_at call start tag.state.work] at replay
  have agrees : matched call ↔ tagDifferenceValue s = 0#64 := tag_matches call start tag.state hasTag tag.expected
  have next : out.rip = wrapperPC base (if matched call then 0x1ea else exitOffset) := by
    rw [result, pc, tag.pc]
    by_cases yes : matched call
    · rw [if_pos (agrees.mp yes), if_pos yes, wrapper_pc_plus]
    · rw [if_neg (fun h => yes (agrees.mpr h)), if_neg yes, wrapper_pc_plus]
      rfl
  have kept (r : GPR) (a : r ≠ .rax) (c : r ≠ .rcx) (d : r ≠ .rdx) : out.regs.get r = s.regs.get r := by
    rw [result]
    exact tag_gate_kept s tag.state.live exit r a c d
  have work : WorkRegisters call out := by
    constructor
    · apply tag.state.work.arguments.kept
      intro r member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl <;> exact kept _ (by decide) (by decide) (by decide)
    · rw [kept _ (by decide) (by decide) (by decide)]
      exact tag.state.work.count
  have mem : out.mem = s.mem := by rw [result]; exact memory
  have savedStack : out.regs.get .rsp = wrapperStack call.cpu := by rw [result]; exact stack.trans tag.state.stack
  have code : out.regs.get .rax = 3#64 := by rw [result]; exact status
  have cursor : out.regs.get .rcx = call.cpu.regs.get .rdx + BitVec.ofNat 64 call.sealed.offset := by
    rw [result, input, ciphertext_at call start tag.state.work]
  refine ⟨replay, ⟨next, code, cursor, ⟨savedStack, active, work, ?_, ?_, ?_⟩⟩⟩
  · exact (congrArg (fun m : Mem => gcmBlockValue (blockAt m (wrapperStack call.cpu + 768#64))) mem).trans tag.state.accum
  · exact tag.state.material.preserved (fun p _ => congrArg (fun m : Mem => m.read p) mem)
  · intro p off
    rw [mem]
    exact tag.state.frame p off

end Crypto.AES128GCMAD.X86_64
