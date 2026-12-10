import Proofs.BlsFpPow.RISCVStandardAccumulatorSeed

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.BlsFpPow.RISCV64 (Op execute runCopy Copied)
open Crypto.Poly1305.RISCV64 (scalar)
open Crypto.BlsFp12Conjugate.RISCV64 (source target)
open Crypto.Keccak256 (byteLength)

def copyBackArgs : List Op :=
  [.core (scalar (.addi 29 2 48#64) 4), .core (scalar (.add 30 0 2) 2), .core (scalar (.addi 7 0 6#64) 2)]

set_option maxRecDepth 16000 in
theorem copy_back_layout : (addresses copyBackArgs 364).map parse = copyBackArgs.map some := by decide +kernel

theorem copy_back_linear : ∀ op ∈ copyBackArgs, FetchLinear op := by
  intro op h
  simp only [copyBackArgs, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> exact ⟨⟨fun _ => rfl, by decide⟩, fun _ => rfl, fun _ => rfl⟩

theorem copy_back_pointers (s : CPU) :
    PreparedSeed s (execute copyBackArgs s) 8 (s.reg 2#5 + 48#64) (s.reg 2#5) := by
  constructor <;> simp (config := {decide := true}) [execute, copyBackArgs, Op.step, scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.put,
    Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_zero,
    Crypto.RISCV64.CPU.reg, Vector.getElem_set, source, target, BitVec.add_assoc]

theorem copy_back_path {base : Addr} (c : Invocation base) {s : CPU}
    (pc : s.pc = base + 364#64) (images : Images base s) :
    Serial base s (observations copyBackArgs s) (execute copyBackArgs s) :=
  checked_fragment copy_back_layout images.wrapper images.wrapPlacement
    (fetch_linear c copyBackArgs 364 s pc (by decide) (by decide +kernel) images.wrapPlacement copy_back_linear)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 7000000 in
theorem copy_back_exact {base : Addr} (c : Invocation base) {s : CPU} {power : Nat}
    (current : ActiveAccumulator c s 1 power) (pc : s.pc = base + 364#64) (images : Images base s) :
    let first := execute copyBackArgs s
    let out := runCopy first 6
    Serial base s (observations copyBackArgs s ++ repeatedCopyEvents first.pc (source first) (target first) 6) out ∧
      ActiveAccumulator c out 0 power ∧ out.pc = base + 390#64 ∧ out.reg 19#5 = s.reg 19#5 := by
  let first := execute copyBackArgs s
  have setup := copy_back_path c pc images
  have pointers := copy_back_pointers s
  have frame := current.frame.pure pointers.stack pointers.destination pointers.exponent pointers.memory
  have atCopy : first.pc = base + BitVec.ofNat 64 CopySite.product.offset := by
    rw [pointers.pc, pc, BitVec.add_assoc]; rfl
  have src : source first = (slot c.cpu 1).base := by
    rw [pointers.src, current.frame.work.stack, slot_address]; rfl
  have dst : target first = (slot c.cpu 0).base := by
    rw [pointers.dst, current.frame.work.stack, slot_address]; simp
  have apart : (slot c.cpu 0).Disjoint (slot c.cpu 1) := slot_separate c 0 1 (by decide)
  have windows := CopyWindows.intro_regions (slot c.cpu 1) (slot c.cpu 0) rfl rfl src dst
    (c.slotWindow 1) (c.slotWindow 0)
    (fun p h => frame.work.readable_stack p (slot_in_stack c 1 h))
    (fun p h => frame.work.writable_stack p (slot_in_stack c 0 h)) (.inr apart)
  have placed := images.wrapper_run setup
  obtain ⟨copied, effect⟩ := run_copy_exact c .product first atCopy pointers.count placed.wrapper placed.wrapPlacement windows 6 (by decide)
  let out := runCopy first 6
  have after := frame.copied copied effect 0 dst
  refine ⟨setup.append copied, ⟨after, ?_, ?_⟩, ?_, ?_⟩
  · unfold slotWords
    rw [← dst, Copied.words effect, src, pointers.memory, ← slotWords]
    exact current.value
  · intro i positive
    have disjoint := small_slot_digit_separate c 0 (by decide) i positive
    rw [Copied.keeps_slot c effect dst disjoint, slotWords, pointers.memory, ← slotWords]
    exact current.entries i positive
  · rw [effect.pc, if_pos rfl, atCopy, BitVec.add_assoc]; rfl
  · exact (copy_keeps_counter first 6).trans (by
      simp (config := {decide := true}) [first, execute, copyBackArgs, Op.step, scalar,
        Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
        Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance])

end Crypto.BlsFpPow.RISCV64.Standard
