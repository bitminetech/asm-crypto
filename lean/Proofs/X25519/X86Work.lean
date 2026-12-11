import Proofs.X25519.X86PreparedCall
import Proofs.X25519.X86ScalarLeaves
import Proofs.X25519MulStandard.X86Frame

namespace Crypto.X25519.Ladder.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView byteView_write64 savedReg)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.Poly1305.X86_64 (loaded)
open Crypto.X25519.Add (Words FieldElement)
open Crypto.X25519.Add.ARM64 (storeWords)
open Crypto.X25519.Invert.ARM64 (storeWords_eq translated_difference)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)

def WorkProgram : Work → List Instr
  | .add .. => Crypto.Ed25519.Add.X86_64.program
  | .sub .. => Crypto.Ed25519.Sub.X86_64.program
  | .scale .. => Crypto.X25519.MulA24.X86_64.program
  | .mul .. => Crypto.X25519.Mul.Standard.X86_64.program

def WorkImage : Work → List (Array UInt8)
  | .add .. => Crypto.Ed25519.Add.X86_64.instructions
  | .sub .. => Crypto.Ed25519.Sub.X86_64.instructions
  | .scale .. => Crypto.X25519.MulA24.X86_64.instructions
  | .mul .. => Crypto.X25519.Mul.Standard.X86_64.instructions

structure WorkResult (base : Val) (i : Fin 24) (job : Work) (s out : Cpu) : Prop where
  replay : out = execute (WorkProgram job) (called i s)
  call : CallEffect base i s
  sp : out.regs.get .rsp = s.regs.get .rsp
  pc : out.rip = base + BitVec.ofNat 64 (callOffset i) + 5#64
  live : out.ms = none
  saved : ∀ r ∈ [.rbp, .rbx, .r12, .r13, .r14, .r15], out.regs.get r = s.regs.get r
  output : ∃ output, job.returned (fieldImage s) output ∧
    fieldImage out = (fieldImage s).store job.target output
  cells : ∀ p, 32 ≤ (p - (s.regs.get .rsp + BitVec.ofNat 64 job.target.offset)).toNat →
    80 ≤ (p - (s.regs.get .rsp - 80#64)).toNat → (byteView out.mem).cells p = (byteView s.mem).cells p

theorem link_separation {base : Val} {i : Fin 24} {s : Cpu} {dst : Slot} {dstReg : GPR}
    (effect : CallEffect base i s) (pointer : (called i s).regs.get dstReg =
      s.regs.get .rsp + BitVec.ofNat 64 dst.offset) (j : Fin 8) :
    32 ≤ ((called i s).regs.get .rsp + BitVec.ofNat 64 j.val - (called i s).regs.get dstReg).toNat := by
  rw [effect.stack, pointer, BitVec.sub_eq_add_neg (s.regs.get .rsp), BitVec.add_assoc, translated_difference]
  have offset : dst.offset ≤ 480 := by cases dst <;> decide
  have hi := j.isLt
  rw [BitVec.toNat_sub]
  have sign : (-8#64 + BitVec.ofNat 64 j.val).toNat = 2 ^ 64 - 8 + j.val := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j.val < 2 ^ 64)]
    change (2 ^ 64 - 8 + j.val) % 2 ^ 64 = _
    rw [Nat.mod_eq_of_lt (by omega : 2 ^ 64 - 8 + j.val < 2 ^ 64)]
  rw [sign, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dst.offset < 2 ^ 64)]
  have round : 2 ^ 64 - dst.offset + (2 ^ 64 - 8 + j.val) =
      (2 ^ 64 - 8 - dst.offset + j.val) + 2 ^ 64 := by omega
  rw [round, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : 2 ^ 64 - 8 - dst.offset + j.val < 2 ^ 64)]
  omega

theorem callOutside (sp p : Val) (outside : 80 ≤ (p - (sp - 80#64)).toNat) :
    8 ≤ (p - (sp - 8#64)).toNat := by
  by_contra small
  have difference : p - (sp - 80#64) = (p - (sp - 8#64)) + 72#64 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg, BitVec.add_assoc]
    rfl
  rw [difference, BitVec.toNat_add] at outside
  change 80 ≤ ((p - (sp - 8#64)).toNat + 72) % 2 ^ 64 at outside
  rw [Nat.mod_eq_of_lt (by omega : (p - (sp - 8#64)).toNat + 72 < 2 ^ 64)] at outside
  omega

set_option maxRecDepth 8192 in
private theorem finish_nonmul {base : Val} {i : Fin 24} {job : Work} {s out : Cpu} {dstReg : GPR}
    (effect : CallEffect base i s)
    {answer : Words} (exec : out = execute (WorkProgram job) (called i s))
    (result : StoresAndReturns dstReg (called i s) out answer)
    (target : (called i s).regs.get dstReg = s.regs.get .rsp + BitVec.ofNat 64 job.target.offset)
    (value : job.returned (fieldImage s) answer.bytes) :
    WorkResult base i job s out := by
  have sp := result.stack.trans ((congrArg (· + 8#64) effect.stack).trans (BitVec.sub_add_cancel _ _))
  have image := result.memory
  rw [target, effect.memory] at image
  have fields : fieldImage out = (fieldImage s).store job.target answer.bytes := by
    unfold fieldImage
    rw [sp, image, ARM64.fieldImage_store, call_word_outside]
  refine ⟨exec, effect, sp, result.returned.trans effect.link, result.live,
    fun r keep => (result.saved r keep).trans (effect.saved r keep), ⟨answer.bytes, value, fields⟩, ?_⟩
  intro p elsewhere below
  rw [image, storeWords_eq, byteView_write64]
  rw [writeWords_outside _ _ _ 4 p elsewhere]
  have second := writeWords_outside (byteView s.mem) (s.regs.get .rsp - 8#64)
    (fun _ => base + BitVec.ofNat 64 (callOffset i) + 5#64) 1 p (callOutside _ _ below)
  have byte : (byteView s.mem).write64 (s.regs.get .rsp - 8#64)
      (base + BitVec.ofNat 64 (callOffset i) + 5#64) =
      writeWords (byteView s.mem) (s.regs.get .rsp - 8#64)
        (fun _ => base + BitVec.ofNat 64 (callOffset i) + 5#64) 1 := by
    simp [writeWords]
  exact (congrArg (fun m : Arm64.Memory => m.cells p) byte).trans second

theorem work_add {base : Val} {i : Fin 24} {s : Cpu} {dst left right : Slot}
    (effect : CallEffect base i s)
    (plan : argumentsAt i = workArguments (.add dst left right))
    (returnTarget : canonical (base + BitVec.ofNat 64 (callOffset i) + 5#64) = true) :
    WorkResult base i (.add dst left right) s (execute (WorkProgram (.add dst left right)) (called i s)) := by
  let c := called i s
  have destination : c.regs.get .rdx = s.regs.get .rsp + BitVec.ofNat 64 dst.offset :=
    effect.pointers 2 dst (by rw [plan]; rfl)
  have first : (Crypto.Ed25519.Add.X86_64.inputA c).bytes = fieldImage s left :=
    effect.field_inputs 0 left (by rw [plan]; rfl)
  have second : (Crypto.Ed25519.Add.X86_64.inputB c).bytes = fieldImage s right :=
    effect.field_inputs 1 right (by rw [plan]; rfl)
  obtain ⟨result, sum⟩ := add_returns c effect.live
    (effect.link.symm ▸ returnTarget) (link_separation effect destination)
  rw [first, second] at sum
  exact finish_nonmul effect rfl result destination sum

theorem work_sub {base : Val} {i : Fin 24} {s : Cpu} {dst left right : Slot}
    (effect : CallEffect base i s)
    (plan : argumentsAt i = workArguments (.sub dst left right))
    (returnTarget : canonical (base + BitVec.ofNat 64 (callOffset i) + 5#64) = true) :
    WorkResult base i (.sub dst left right) s (execute (WorkProgram (.sub dst left right)) (called i s)) := by
  let c := called i s
  have destination : c.regs.get .rdx = s.regs.get .rsp + BitVec.ofNat 64 dst.offset :=
    effect.pointers 2 dst (by rw [plan]; rfl)
  have first : (Crypto.Ed25519.Sub.X86_64.inputA c).bytes = fieldImage s left :=
    effect.field_inputs 0 left (by rw [plan]; rfl)
  have second : (Crypto.Ed25519.Sub.X86_64.inputB c).bytes = fieldImage s right :=
    effect.field_inputs 1 right (by rw [plan]; rfl)
  obtain ⟨result, difference⟩ := sub_returns c effect.live
    (effect.link.symm ▸ returnTarget) (link_separation effect destination)
  rw [first, second] at difference
  exact finish_nonmul effect rfl result destination difference

theorem work_scale {base : Val} {i : Fin 24} {s : Cpu} {dst left : Slot}
    (effect : CallEffect base i s)
    (plan : argumentsAt i = workArguments (.scale dst left))
    (returnTarget : canonical (base + BitVec.ofNat 64 (callOffset i) + 5#64) = true) :
    WorkResult base i (.scale dst left) s (execute (WorkProgram (.scale dst left)) (called i s)) := by
  let c := called i s
  have destination : c.regs.get .rsi = s.regs.get .rsp + BitVec.ofNat 64 dst.offset :=
    effect.pointers 1 dst (by rw [plan]; rfl)
  have first : (Crypto.X25519.MulA24.X86_64.inputA c).bytes = fieldImage s left :=
    effect.field_inputs 0 left (by rw [plan]; rfl)
  obtain ⟨result, scaled⟩ := scale_returns c effect.live
    (effect.link.symm ▸ returnTarget) (link_separation effect destination)
  rw [first] at scaled
  exact finish_nonmul effect rfl result destination scaled

end Crypto.X25519.Ladder.X86_64
