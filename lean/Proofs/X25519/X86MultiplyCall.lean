import Proofs.X25519.X86Work
import Proofs.X25519MulStandard.X86Native
import Proofs.X25519MulStandard.X86Frame

namespace Crypto.X25519.Ladder.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView byteView_write64 savedReg)
open Crypto.Poly1305.X86_64 (Replay loaded CodeAuthority)
open Crypto.X25519.Mul.Standard.X86_64 (productStack stackBase writes native_trace answer answer_reference
  SpanOutside serial_effect program_frame)
open Crypto.X25519.Invert.ARM64 (storeWords_eq translated_difference)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)

private theorem writes_byte_view (m : Mem) (start : Val) (values : Nat → Val) (n : Nat) :
    byteView (writes m start values n) = writeWords (byteView m) start values n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [writes, writeWords, byteView_write64, ih, Nat.mul_comm n 8]

theorem stack_address {base : Val} {i : Fin 24} {s : Cpu} (call : CallEffect base i s) :
    stackBase (called i s) = s.regs.get .rsp - 80#64 := by
  rw [stackBase, call.stack, BitVec.sub_sub]
  rfl

theorem stack_inputs (sp : Val) (slot : Slot) :
    SpanOutside (sp + BitVec.ofNat 64 slot.offset) (sp - 80#64) := by
  intro j k
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.sub_eq_add_neg sp, translated_difference,
    BitVec.sub_eq_add_neg, BitVec.neg_neg, BitVec.toNat_add, BitVec.toNat_ofNat]
  have bounded : slot.offset ≤ 480 := by cases slot <;> decide
  have jFit := j.isLt
  have kFit := k.isLt
  rw [Nat.mod_eq_of_lt (by omega : slot.offset + (8 * j.val + k.val) < 2 ^ 64)]
  change 64 ≤ (slot.offset + (8 * j.val + k.val) + 80) % 2 ^ 64
  rw [Nat.mod_eq_of_lt (by omega : slot.offset + (8 * j.val + k.val) + 80 < 2 ^ 64)]
  omega

private theorem is_saved (r : GPR) (hit : r ∈ [.rbp, .rbx, .r12, .r13, .r14, .r15]) :
    ∃ i : Fin 6, savedReg i = r := by
  have all : ∀ r : GPR, r ∈ [.rbp, .rbx, .r12, .r13, .r14, .r15] → ∃ i : Fin 6, savedReg i = r := by
    decide +kernel
  exact all r hit

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem work_multiply {base : Val} {i : Fin 24} {s : Cpu} {dst left right : Slot} {authority : Authority}
    (call : CallEffect base i s) (plan : argumentsAt i = workArguments (.mul dst left right))
    (ret : canonical (base + BitVec.ofNat 64 (callOffset i) + 5#64) = true)
    (code : loaded Crypto.X25519.Mul.Standard.X86_64.instructions (calleeAddress base i) (called i s))
    (codeRights : CodeAuthority Crypto.X25519.Mul.Standard.X86_64.instructions (calleeAddress base i) authority)
    (grants : Crypto.X25519.Mul.Standard.X86_64.Grants authority (called i s)) :
    let out := execute (WorkProgram (.mul dst left right)) (called i s)
    WorkResult base i (.mul dst left right) s out ∧ ∃ events,
      Replay Crypto.X25519.Mul.Standard.X86_64.instructions (calleeAddress base i) authority (called i s)
        (WorkProgram (.mul dst left right)) events out := by
  let c := called i s
  let out := execute (WorkProgram (.mul dst left right)) c
  have da : c.regs.get .rdx = s.regs.get .rsp + BitVec.ofNat 64 dst.offset :=
    call.pointers 2 dst (by rw [plan]; rfl)
  have la : c.regs.get .rdi = s.regs.get .rsp + BitVec.ofNat 64 left.offset :=
    call.pointers 0 left (by rw [plan]; rfl)
  have ra : c.regs.get .rsi = s.regs.get .rsp + BitVec.ofNat 64 right.offset :=
    call.pointers 1 right (by rw [plan]; rfl)
  have region : stackBase c = s.regs.get .rsp - 80#64 := stack_address call
  have apartLeft : SpanOutside (c.regs.get .rdi) (stackBase c) := by rw [la, region]; exact stack_inputs _ _
  have apartRight : SpanOutside (c.regs.get .rsi) (stackBase c) := by rw [ra, region]; exact stack_inputs _ _
  have link := call.link.symm ▸ ret
  have linkApart := link_separation call da
  obtain ⟨events, run⟩ := native_trace c call.nativePC call.live code codeRights grants apartRight apartLeft link linkApart
  have serial := serial_effect c call.live apartRight apartLeft link linkApart
  have saved := (program_frame run).1
  have answer := answer_reference c
  have srcA : (Crypto.X25519.Mul.Standard.X86_64.inputB c).bytes = fieldImage s left :=
    call.field_inputs 0 left (by rw [plan]; rfl)
  have srcB : (Crypto.X25519.Mul.Standard.X86_64.inputA c).bytes = fieldImage s right :=
    call.field_inputs 1 right (by rw [plan]; rfl)
  rw [srcA, srcB] at answer
  have product : Crypto.X25519.Mul.RepresentsProduct (fieldImage s left) (fieldImage s right) (Crypto.X25519.Mul.Standard.X86_64.answer c).bytes := by
    unfold Crypto.X25519.Mul.RepresentsProduct Crypto.X25519.Mul.productReference at answer ⊢
    rw [Nat.mul_comm]
    exact answer
  have stable : out.regs.get .rsp = s.regs.get .rsp :=
    serial.stack.trans ((congrArg (· + 8#64) call.stack).trans (BitVec.sub_add_cancel _ _))
  have stackMem : ARM64.fieldImage (byteView (productStack c)) (s.regs.get .rsp) =
      fieldImage s := by
    unfold productStack fieldImage
    rw [writes_byte_view, region]
    rw [show s.regs.get .rsp - 80#64 = s.regs.get .rsp - BitVec.ofNat 64 (8 * (8 + 2)) from rfl]
    rw [below_slots_with_gap _ _ _ 8 2 (by decide), call.memory, call_word_outside]
  have resultMemory : byteView out.mem =
      Crypto.X25519.Add.ARM64.storeWords (byteView (productStack c)) (c.regs.get .rdx)
        (Crypto.X25519.Mul.Standard.X86_64.answer c) := by
    unfold out
    change byteView (execute Crypto.X25519.Mul.Standard.X86_64.program c).mem = _
    rw [serial.memory, writes_byte_view, storeWords_eq]
    rfl
  have values : fieldImage out = (fieldImage s).store dst (Crypto.X25519.Mul.Standard.X86_64.answer c).bytes := by
    unfold fieldImage
    rw [stable, resultMemory, da, ARM64.fieldImage_store, stackMem]
    rfl
  refine ⟨⟨rfl, call, stable, serial.returns.trans call.link, serial.live, ?_,
    ⟨_, product, values⟩, ?_⟩, ⟨events, run⟩⟩
  · intro r hit
    obtain ⟨j, eq⟩ := is_saved r hit
    exact ((congrArg (fun reg => out.regs.get reg) eq).symm.trans
      ((saved j).trans (congrArg (fun reg => c.regs.get reg) eq))).trans (call.saved r hit)
  · intro p offOutput offStack
    rw [resultMemory, storeWords_eq, da, writeWords_outside _ _ _ _ _ offOutput]
    unfold productStack
    rw [writes_byte_view, region, writeWords_outside _ _ _ _ _ (by omega : 8 * 8 ≤
      (p - (s.regs.get .rsp - 80#64)).toNat), call.memory, byteView_write64]
    have exclude := callOutside (s.regs.get .rsp) p offStack
    have step := writeWords_outside (byteView s.mem) (s.regs.get .rsp - 8#64)
      (fun _ => base + BitVec.ofNat 64 (callOffset i) + 5#64) 1 p exclude
    simpa [writeWords] using step

end Crypto.X25519.Ladder.X86_64
