import Proofs.Ed25519PublicKey.X86PointMulReference
import Proofs.Ed25519PublicKey.NeutralPointWords
import Proofs.Poly1305.X86AeadEffects

namespace Crypto.Ed25519.PublicKey.X86_64

open X86
open Crypto.ARM64.Imported
open Crypto.Ed25519.PublicKey (neutral prefixPoint PointWords ExtendedPoint neutralWordValue
  neutralWritten_coordinate neutralCoordinateWords neutralWords_reference)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.Poly1305.X86_64 (storeImmediate store_immediate_effect)
open Crypto.X25519.Add.ARM64 (readWords)
open Crypto.X25519.Add.X86_64 (memoryWords)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)

private theorem neutralWord_effect (s : Cpu) (i : Nat) (live : s.ms = none) :
    let out := step (neutralWord i) s
    out.mem = s.mem.writeSize .q (s.regs.get .rsp + BitVec.ofNat 64 (8 * i)) (neutralWordValue i) ∧
      out.regs = s.regs ∧ out.ms = none := by
  change let out := step (storeImmediate .rsp (BitVec.ofNat 64 (8 * i)) (neutralWordValue i)
    (if i = 0 then 8 else 9)) s
    out.mem = _ ∧ out.regs = _ ∧ out.ms = _
  rw [store_immediate_effect _ _ _ _ _ live]
  exact ⟨rfl, rfl, live⟩

def neutralPrefix (s : Cpu) (n : Nat) := run ((List.range n).map neutralWord) s

theorem neutralPrefix_effect (s : Cpu) (n : Nat) (running : s.ms = none) :
    let out := neutralPrefix s n
    byteView out.mem = writeWords (byteView s.mem) (s.regs.get .rsp) neutralWordValue n ∧
      out.regs = s.regs ∧ out.ms = none := by
  induction n with
  | zero => exact ⟨rfl, rfl, running⟩
  | succ n ih =>
    let mid := neutralPrefix s n
    have shape : neutralPrefix s (n + 1) = step (neutralWord n) mid := by
      simp only [neutralPrefix, List.range_succ, List.map_append, List.map_cons, List.map_nil, run, List.foldl_append,
        List.foldl_cons, List.foldl_nil, mid]
    rw [shape]
    have actual := neutralWord_effect mid n ih.2.2
    refine ⟨?_, actual.2.1.trans ih.2.1, actual.2.2⟩
    rw [actual.1, byteView_write64, ih.1, ih.2.1]
    rfl

theorem mulIndex_effect (s : Cpu) (running : s.ms = none) :
    let out := run mulIndexCode s
    out.mem = s.mem ∧ out.regs.get .rsp = s.regs.get .rsp ∧ out.regs.get .r12 = 255#64 := by
  change let out := step ⟨.mov .d (.reg .r12) (.imm 255#64), 6⟩ s
    out.mem = s.mem ∧ out.regs.get .rsp = s.regs.get .rsp ∧ out.regs.get .r12 = 255#64
  rw [step_mov_reg_imm _ _ _ running]
  simp (config := {decide := true}) [Regs.get_set_ne, Regs.get_set_same, Value.writeView, Value.trunc]

private theorem fieldAt_byteView (s : Cpu) (addr : Val) :
    fieldAt s addr = (readWords (byteView s.mem) addr).bytes := by
  unfold fieldAt memoryWords readWords
  rw [byteView_read64, byteView_read64, byteView_read64, byteView_read64]

theorem neutralCode_initializes (s : Cpu) (running : s.ms = none)
    (ready : (run neutralCode s).ms = none) :
    accumulator (run mulIndexCode (run neutralCode s)) = neutral := by
  let out := run neutralCode s
  let start := run mulIndexCode out
  have state := neutralPrefix_effect s 16 running
  have placed := mulIndex_effect out ready
  have finalSP : start.regs.get .rsp = s.regs.get .rsp := by
    rw [show start.regs.get .rsp = _ from placed.2.1, show out.regs = _ from state.2.1]
  have finalMem : byteView start.mem = writeWords (byteView s.mem) (s.regs.get .rsp) neutralWordValue 16 := by
    rw [show start.mem = _ from placed.1]
    exact state.1
  change (pointAt start (start.regs.get .rsp)).point = neutral
  rw [finalSP]
  let base := s.regs.get .rsp
  have field (i : Fin 4) : fieldAt start (base + BitVec.ofNat 64 (32 * i.val)) =
      (neutralCoordinateWords i.val).bytes := by
    rw [fieldAt_byteView, finalMem]
    exact congrArg Crypto.X25519.Add.Words.bytes (neutralWritten_coordinate (byteView s.mem) base i)
  have zero : fieldAt start base = (neutralCoordinateWords 0).bytes := by simpa using field 0
  have one : fieldAt start (base + 32) = (neutralCoordinateWords 1).bytes := field 1
  have two : fieldAt start (base + 64) = (neutralCoordinateWords 2).bytes := field 2
  have three : fieldAt start (base + 96) = (neutralCoordinateWords 3).bytes := field 3
  change (pointAt start base).point = neutral
  rw [pointAt, zero, one, two, three]
  exact neutralWords_reference

theorem mulEntered_initial (s : Cpu) (q : ExtendedPoint) (scalar : Nat)
    (running : (mulBaseSaved s).ms = none)
    (ready : (mulNeutral s).ms = none) :
    accumulator (mulEntered s) = prefixPoint q scalar 256 0 :=
  neutralCode_initializes (mulBaseSaved s) running ready

end Crypto.Ed25519.PublicKey.X86_64
