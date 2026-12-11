import Proofs.X25519.RISCV64ScalarLeaves
import Proofs.X25519MulStandard.RISCV64Public
import Proofs.X25519Invert.ARM64EntryValue

namespace Crypto.X25519.Ladder.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Add (Words)
open Crypto.X25519.Add.ARM64 (readWords storeWords)
open Crypto.Poly1305.RISCV64 (execute Replay loaded CodeGrants)
open Crypto.X25519.Mul.Standard.RISCV64
  (program inputA inputB answer answer_reference stackImage stackBase nthWord Grants native_trace)
open Crypto.X25519.Invert.ARM64 (translated_difference storeWords_eq)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)

structure MultiplyCall (base : Addr) (i : Fin 24) (dst left right : Slot) (s out : CPU) : Prop where
  output : Work.returned (fieldImage s) (.mul dst left right) (fieldImage out dst)
  values : fieldImage out = (fieldImage s).store dst (fieldImage out dst)
  ret : out.pc = (base + BitVec.ofNat 64 (callOffset i) + 4) &&& ~~~(1#64)
  stack : out.reg 2 = s.reg 2
  saved : ∀ r, holdsWorkRegister r → out.reg r = (called i s).reg r
  frame : ∀ p, 32 ≤ (p - (s.reg 2 + BitVec.ofNat 64 dst.offset)).toNat →
    64 ≤ (p - (s.reg 2 - 64#64)).toNat → out.mem.cells p = s.mem.cells p

private theorem keeps_field_scratch (s : CPU) (slot : Slot) :
    ARM64.fieldImage (stackImage s) (s.reg 2) slot = ARM64.fieldImage s.mem (s.reg 2) slot := by
  apply congrArg Words.bytes
  apply ARM64.slotWords_of_cells
  intro j bound
  unfold stackImage
  apply writeWords_outside
  change 64 ≤ (s.reg 2 + BitVec.ofNat 64 (slot.offset + j) - (s.reg 2 - 64#64)).toNat
  rw [BitVec.sub_eq_add_neg (s.reg 2), translated_difference, BitVec.sub_eq_add_neg, BitVec.neg_neg,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  have maximum : slot.offset ≤ 480 := by cases slot <;> decide
  rw [Nat.mod_eq_of_lt (by omega : slot.offset + j < 2 ^ 64)]
  change 64 ≤ (slot.offset + j + 64) % 2 ^ 64
  rw [Nat.mod_eq_of_lt (by omega : slot.offset + j + 64 < 2 ^ 64)]
  omega

theorem multiply_value {base : Addr} {s : CPU} {i : Fin 24} (args : CallEffect base i s)
    (dst left right : Slot) (plan : argumentsAt i = workArguments (.mul dst left right)) :
    MultiplyCall base i dst left right s (execute program (called i s)) := by
  let c := called i s
  let out := execute program c
  have effect := Crypto.X25519.Mul.Standard.RISCV64.serial_effect c
  have dstPtr : c.reg 12 = s.reg 2 + BitVec.ofNat 64 dst.offset :=
    args.arguments 2 dst (by rw [plan]; rfl)
  have leftPtr : c.reg 10 = s.reg 2 + BitVec.ofNat 64 left.offset :=
    args.arguments 0 left (by rw [plan]; rfl)
  have rightPtr : c.reg 11 = s.reg 2 + BitVec.ofNat 64 right.offset :=
    args.arguments 1 right (by rw [plan]; rfl)
  have exactL : (inputA c).bytes = fieldImage s left := by
    change (readWords c.mem (c.reg 10)).bytes = _
    rw [leftPtr, args.memory]
    rfl
  have exactR : (inputB c).bytes = fieldImage s right := by
    change (readWords c.mem (c.reg 11)).bytes = _
    rw [rightPtr, args.memory]
    rfl
  have stack : out.reg 2 = s.reg 2 := effect.stack.trans args.stack
  have memory : out.mem = storeWords (stackImage c) (s.reg 2 + BitVec.ofNat 64 dst.offset) (answer c) := by
    rw [effect.memory, ← dstPtr, storeWords_eq]
    rfl
  have unchanged : ARM64.fieldImage (stackImage c) (s.reg 2) = fieldImage s := by
    funext slot
    have kept := keeps_field_scratch c slot
    rw [show c.reg 2 = s.reg 2 from args.stack, show c.mem = s.mem from args.memory] at kept
    exact kept
  have wrote : fieldImage out = (fieldImage s).store dst (answer c).bytes := by
    unfold fieldImage
    rw [stack, memory, ARM64.fieldImage_store, unchanged]
    rfl
  have atDst : fieldImage out dst = (answer c).bytes := by
    rw [wrote, FieldImage.store, if_pos rfl]
  refine ⟨?_, ?_, effect.ret.trans (congrArg (fun p : Addr => p &&& ~~~1#64) args.link), stack, ?_, ?_⟩
  · change Crypto.X25519.Mul.RepresentsProduct (fieldImage s left) (fieldImage s right) _
    rw [atDst, ← exactL, ← exactR]
    exact answer_reference c
  · rw [atDst]
    exact wrote
  · intro r held
    apply Crypto.X25519.Mul.Standard.RISCV64.native_registers
    simp only [holdsWorkRegister, List.mem_cons, List.not_mem_nil, or_false] at held
    rcases held with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro p offDst offStack
    rw [memory, storeWords_eq, writeWords_outside _ _ _ _ _ offDst]
    unfold stackImage
    have scratch : stackBase c = s.reg 2 - 64#64 := by
      unfold stackBase
      rw [args.stack]
      rfl
    rw [scratch, writeWords_outside _ _ _ _ _ offStack, args.memory]

set_option maxRecDepth 8192 in
theorem multiply_path {base : Addr} {s : CPU} {i : Fin 24} (args : CallEffect base i s)
    (dst left right : Slot) (plan : argumentsAt i = workArguments (.mul dst left right))
    (code : loaded Crypto.X25519.Mul.Standard.RISCV64.instructions (base + BitVec.ofNat 64 (routineOffset .mul)) (called i s))
    (permission : CodeGrants Crypto.X25519.Mul.Standard.RISCV64.instructions (base + BitVec.ofNat 64 (routineOffset .mul)) (called i s))
    (grants : Grants (called i s)) :
    ∃ trace, Replay Crypto.X25519.Mul.Standard.RISCV64.instructions (base + BitVec.ofNat 64 (routineOffset .mul)) (called i s) program trace
      (execute program (called i s)) := by
  have native := args.target
  rw [plan] at native
  exact native_trace (called i s) native code permission grants

end Crypto.X25519.Ladder.RISCV64
