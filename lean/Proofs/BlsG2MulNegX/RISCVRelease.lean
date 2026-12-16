import Proofs.BlsG2MulNegX.RISCVSpill

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5500000
namespace Crypto.BlsG2MulNegX.RISCV64
open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations)
open Crypto.BlsG1Double.RISCV64 (ReturnFacts)
open Crypto.HMACSHA256.ARM64 (writeWords read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlots)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.BlsG2Double.RISCV64 (read_slice write_slice)
open Crypto.Baseline (Region)
variable {base : Addr} {c : Invocation base} {s t : CPU}

private theorem reload (s : CPU) (i : Fin 13) (used : i.val ≠ 1) :
    (execute leave s).reg (frameSlot i.val).register =
      s.mem.read64 (s.reg 2 + BitVec.ofNat 64 (8 * i.val)) := by
  have cs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
  rcases cs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact False.elim (used rfl) | simp (config := {decide := true})
    [leave,saved,frameSlot,frameSlots,execute, Op.step, scalar, Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    CPU.put, CPU.advance, CPU.write, CPU.reg, BitVec.add_assoc]

  all_goals rfl

private theorem finish (s : CPU) :
    let t := execute leave s
    t.mem = s.mem ∧ t.reg 8 = s.reg 8 ∧ t.reg 10 = s.reg 10 ∧
    t.reg 2 = s.reg 2 + 112#64 ∧ t.pc = t.reg 1 &&& ~~~1#64 := by
  simp (config := {decide := true}) [leave,saved,execute, Op.step, scalar, Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    CPU.put, CPU.advance, CPU.write, CPU.reg, BitVec.add_assoc]

attribute [local irreducible] execute

theorem release (c : Invocation base) (sp : s.reg 2 = (frame c.cpu).base)
    (s0 : s.reg 8 = c.cpu.reg 8) (stored : Saved c.cpu s) (status : s.reg 10 = 0#64) :
    ReturnFacts c.cpu (execute leave s) ∧ (execute leave s).reg 10 = 0#64 ∧ (execute leave s).mem = s.mem := by
  obtain ⟨mem,keep,a,b,d⟩ := finish s
  have back (i : Fin 13) : (execute leave s).reg (frameSlot i.val).register =
      c.cpu.reg (frameSlot i.val).register := by
    by_cases eq : i = 1
    · subst i;exact keep.trans s0
    rw [reload s i (by omega),sp]
    exact stored.word (frame_valid c) i (by omega)
  refine ⟨⟨?_,?_,back⟩,a.trans status,mem⟩
  · have link : (execute leave s).reg 1 = c.cpu.reg 1 := back 0
    rw [d,link]
    exact Crypto.HMACSHA256.RISCV64.aligned_link _ c.returnAligned
  · change (execute leave s).reg 2 = c.cpu.reg 2
    rw [b,sp]
    exact BitVec.sub_add_cancel _ _

#print axioms release
end Crypto.BlsG2MulNegX.RISCV64
