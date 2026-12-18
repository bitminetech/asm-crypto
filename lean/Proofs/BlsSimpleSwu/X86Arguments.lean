import Proofs.BlsSimpleSwu.X86Code
import Proofs.Poly1305.X86MacFragments
import Proofs.Poly1305.X86AeadCode

set_option maxRecDepth 30000
set_option maxHeartbeats 16000000
namespace Crypto.BlsSimpleSwu.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (leaWord)

inductive CallSite where
  | squareU | scale | squareZ | denom | timesA
  | invZA | exceptionX | negB | invA | ratio
  | invDen | plusOne | normalX | curveOne | rootOne
  | secondX | curveTwo | rootTwo | signU | signY
  | negY

def CallSite.offset : CallSite → Nat
  | .squareU => 38
  | .scale => 60
  | .squareZ => 78
  | .denom => 104
  | .timesA => 228
  | .invZA => 249
  | .exceptionX => 275
  | .negB => 298
  | .invA => 315
  | .ratio => 344
  | .invDen => 365
  | .plusOne => 393
  | .normalX => 422
  | .curveOne => 627
  | .rootOne => 648
  | .secondX => 679
  | .curveTwo => 700
  | .rootTwo => 721
  | .signU => 747
  | .signY => 768
  | .negY => 1154

def CallSite.start : CallSite → Nat
  | .squareU => 30
  | .scale => 43
  | .squareZ => 65
  | .denom => 83
  | .timesA => 208
  | .invZA => 233
  | .exceptionX => 254
  | .negB => 285
  | .invA => 303
  | .ratio => 320
  | .invDen => 349
  | .plusOne => 370
  | .normalX => 398
  | .curveOne => 611
  | .rootOne => 632
  | .secondX => 658
  | .curveTwo => 684
  | .rootTwo => 705
  | .signU => 735
  | .signY => 752
  | .negY => 1138

def CallSite.index : CallSite → Nat
  | .squareU => 10
  | .scale => 13
  | .squareZ => 17
  | .denom => 20
  | .timesA => 52
  | .invZA => 56
  | .exceptionX => 59
  | .negB => 64
  | .invA => 67
  | .ratio => 70
  | .invDen => 74
  | .plusOne => 77
  | .normalX => 81
  | .curveOne => 135
  | .rootOne => 138
  | .secondX => 143
  | .curveTwo => 147
  | .rootTwo => 150
  | .signU => 155
  | .signY => 158
  | .negY => 262

def CallSite.delta (adx : Bool) : CallSite → Int
  | .squareU => if adx then x86ShaSquareDelta else x86SquareDelta
  | .scale => if adx then x86ShaMulDelta else x86MulDelta
  | .squareZ => if adx then x86ShaSquareDelta else x86SquareDelta
  | .denom => if adx then x86ShaAddDelta else x86AddDelta
  | .timesA => if adx then x86ShaMulDelta else x86MulDelta
  | .invZA => if adx then x86ShaInverseDelta else x86InverseDelta
  | .exceptionX => if adx then x86ShaMulDelta else x86MulDelta
  | .negB => if adx then x86ShaNegDelta else x86NegDelta
  | .invA => if adx then x86ShaInverseDelta else x86InverseDelta
  | .ratio => if adx then x86ShaMulDelta else x86MulDelta
  | .invDen => if adx then x86ShaInverseDelta else x86InverseDelta
  | .plusOne => if adx then x86ShaScalarDelta else x86ScalarDelta
  | .normalX => if adx then x86ShaMulDelta else x86MulDelta
  | .curveOne => if adx then x86ShaCurveDelta else x86CurveDelta
  | .rootOne => if adx then x86ShaSqrtDelta else x86SqrtDelta
  | .secondX => if adx then x86ShaMulDelta else x86MulDelta
  | .curveTwo => if adx then x86ShaCurveDelta else x86CurveDelta
  | .rootTwo => if adx then x86ShaSqrtDelta else x86SqrtDelta
  | .signU => if adx then x86ShaSignDelta else x86SignDelta
  | .signY => if adx then x86ShaSignDelta else x86SignDelta
  | .negY => if adx then x86ShaNegDelta else x86NegDelta

def CallSite.call (site : CallSite) (adx : Bool) : Instr :=
  ⟨.call (.rel (BitVec.ofInt 64 (site.delta adx - site.offset - 5))), 5⟩

def oneDelta (adx : Bool) : Nat := if adx then x86ShaOneDelta else x86OneDelta

def oneAddress (adx : Bool) : Instr :=
  ⟨.lea .q .rdx {ripRel := true, disp := BitVec.ofNat 64 (oneDelta adx - 393)}, 7⟩

def CallSite.arguments (adx : Bool) : CallSite → List Instr
  | .squareU => [leaWord .rdi .rbp 0 4, leaWord .rsi .rsp 0 4]
  | .scale => [leaWord .rdi .r12 192 8, leaWord .rsi .rsp 0 4, leaWord .rdx .rsp 96 5]
  | .squareZ => [leaWord .rdi .rsp 96 5, leaWord .rsi .rsp 192 8]
  | .denom => [leaWord .rdi .rsp 192 8, leaWord .rsi .rsp 96 5, leaWord .rdx .rsp 288 8]
  | .timesA => [leaWord .rdi .r12 192 8, leaWord .rsi .r12 0 4, leaWord .rdx .rsp 672 8]
  | .invZA => [leaWord .rdi .rsp 672 8, leaWord .rsi .rsp 768 8]
  | .exceptionX => [leaWord .rdi .r12 96 5, leaWord .rsi .rsp 768 8, leaWord .rdx .rsp 288 8]
  | .negB => [leaWord .rdi .r12 96 5, leaWord .rsi .rsp 384 8]
  | .invA => [leaWord .rdi .r12 0 4, leaWord .rsi .rsp 672 8]
  | .ratio => [leaWord .rdi .rsp 384 8, leaWord .rsi .rsp 672 8, leaWord .rdx .rsp 768 8]
  | .invDen => [leaWord .rdi .rsp 288 8, leaWord .rsi .rsp 672 8]
  | .plusOne => [leaWord .rdi .rsp 672 8, leaWord .rsi .rsp 672 8, oneAddress adx]
  | .normalX => [leaWord .rdi .rsp 768 8, leaWord .rsi .rsp 672 8, leaWord .rdx .rsp 288 8]
  | .curveOne => [leaWord .rdi .rsp 480 8, leaWord .rsi .rsp 384 8]
  | .rootOne => [leaWord .rdi .rsp 384 8, leaWord .rsi .rsp 576 8]
  | .secondX => [leaWord .rdi .rsp 96 5, leaWord .rsi .rsp 288 8, leaWord .rdx .rsp 480 8]
  | .curveTwo => [leaWord .rdi .rsp 480 8, leaWord .rsi .rsp 384 8]
  | .rootTwo => [leaWord .rdi .rsp 384 8, leaWord .rsi .rsp 576 8]
  | .signU => [leaWord .rdi .rbp 0 4, leaWord .rsi .rsp 864 8]
  | .signY => [leaWord .rdi .rsp 576 8, leaWord .rsi .rsp 872 8]
  | .negY => [leaWord .rdi .rsp 576 8, ⟨.mov .d (.reg .rsi) (.imm 96), 5⟩, ⟨.bin .add .q (.reg .rsi) (.reg .rbx), 3⟩]

theorem argument_shapes (adx : Bool) (site : CallSite) :
    ((code adx).drop site.index).take (site.arguments adx).length = site.arguments adx ∧
      (((instructions adx).take site.index).map Array.size).sum = site.start ∧
      (((instructions adx).take (site.index + (site.arguments adx).length)).map Array.size).sum = site.offset := by
  cases adx <;> cases site <;> decide +kernel

def CallSite.first : CallSite → Cpu → Val
  | .squareU => fun s => s.regs.get .rbp
  | .scale => fun s => s.regs.get .r12 + 192
  | .squareZ => fun s => s.regs.get .rsp + 96
  | .denom => fun s => s.regs.get .rsp + 192
  | .timesA => fun s => s.regs.get .r12 + 192
  | .invZA => fun s => s.regs.get .rsp + 672
  | .exceptionX => fun s => s.regs.get .r12 + 96
  | .negB => fun s => s.regs.get .r12 + 96
  | .invA => fun s => s.regs.get .r12
  | .ratio => fun s => s.regs.get .rsp + 384
  | .invDen => fun s => s.regs.get .rsp + 288
  | .plusOne => fun s => s.regs.get .rsp + 672
  | .normalX => fun s => s.regs.get .rsp + 768
  | .curveOne => fun s => s.regs.get .rsp + 480
  | .rootOne => fun s => s.regs.get .rsp + 384
  | .secondX => fun s => s.regs.get .rsp + 96
  | .curveTwo => fun s => s.regs.get .rsp + 480
  | .rootTwo => fun s => s.regs.get .rsp + 384
  | .signU => fun s => s.regs.get .rbp
  | .signY => fun s => s.regs.get .rsp + 576
  | .negY => fun s => s.regs.get .rsp + 576

def CallSite.second : CallSite → Cpu → Val
  | .squareU => fun s => s.regs.get .rsp
  | .scale => fun s => s.regs.get .rsp
  | .squareZ => fun s => s.regs.get .rsp + 192
  | .denom => fun s => s.regs.get .rsp + 96
  | .timesA => fun s => s.regs.get .r12
  | .invZA => fun s => s.regs.get .rsp + 768
  | .exceptionX => fun s => s.regs.get .rsp + 768
  | .negB => fun s => s.regs.get .rsp + 384
  | .invA => fun s => s.regs.get .rsp + 672
  | .ratio => fun s => s.regs.get .rsp + 672
  | .invDen => fun s => s.regs.get .rsp + 672
  | .plusOne => fun s => s.regs.get .rsp + 672
  | .normalX => fun s => s.regs.get .rsp + 672
  | .curveOne => fun s => s.regs.get .rsp + 384
  | .rootOne => fun s => s.regs.get .rsp + 576
  | .secondX => fun s => s.regs.get .rsp + 288
  | .curveTwo => fun s => s.regs.get .rsp + 384
  | .rootTwo => fun s => s.regs.get .rsp + 576
  | .signU => fun s => s.regs.get .rsp + 864
  | .signY => fun s => s.regs.get .rsp + 872
  | .negY => fun s => s.regs.get .rbx + 96

def CallSite.third (adx : Bool) : CallSite → Cpu → Val
  | .squareU => fun s => s.regs.get .rdx
  | .scale => fun s => s.regs.get .rsp + 96
  | .squareZ => fun s => s.regs.get .rdx
  | .denom => fun s => s.regs.get .rsp + 288
  | .timesA => fun s => s.regs.get .rsp + 672
  | .invZA => fun s => s.regs.get .rdx
  | .exceptionX => fun s => s.regs.get .rsp + 288
  | .negB => fun s => s.regs.get .rdx
  | .invA => fun s => s.regs.get .rdx
  | .ratio => fun s => s.regs.get .rsp + 768
  | .invDen => fun s => s.regs.get .rdx
  | .plusOne => fun s => s.rip + BitVec.ofNat 64 (oneDelta adx - 370)
  | .normalX => fun s => s.regs.get .rsp + 288
  | .curveOne => fun s => s.regs.get .rdx
  | .rootOne => fun s => s.regs.get .rdx
  | .secondX => fun s => s.regs.get .rsp + 480
  | .curveTwo => fun s => s.regs.get .rdx
  | .rootTwo => fun s => s.regs.get .rdx
  | .signU => fun s => s.regs.get .rdx
  | .signY => fun s => s.regs.get .rdx
  | .negY => fun s => s.regs.get .rdx

structure Prepared (adx : Bool) (site : CallSite) (s t : Cpu) : Prop where
  first : t.regs.get .rdi = site.first s
  second : t.regs.get .rsi = site.second s
  third : t.regs.get .rdx = site.third adx s
  output : t.regs.get .rbx = s.regs.get .rbx
  input : t.regs.get .rbp = s.regs.get .rbp
  table : t.regs.get .r12 = s.regs.get .r12
  stack : t.regs.get .rsp = s.regs.get .rsp
  memory : t.mem = s.mem
  live : t.ms = none
  pc : t.rip = s.rip + BitVec.ofNat 64 (site.offset - site.start)

private theorem one_effect (adx : Bool) (s : Cpu) (live : s.ms = none) :
    step (oneAddress adx) s =
      { s with
        regs := s.regs.set .rdx (s.rip + BitVec.ofNat 64 (oneDelta adx - 386))
        rip := s.rip + 7#64} := by
  rw [oneAddress, step_lea _ _ _ live]
  · cases adx <;> simp (config := {decide := true}) [Ea.offset, Value.writeView_q,
      oneDelta, x86OneDelta, x86ShaOneDelta, BitVec.add_assoc]
  · rfl

theorem prepare_effect (adx : Bool) (site : CallSite) (s : Cpu) (live : s.ms = none) :
    Prepared adx site s (execute (site.arguments adx) s) := by
  cases site <;>
    simp (disch := exact live) only [CallSite.arguments, execute,
      List.foldl_cons, List.foldl_nil, Crypto.Poly1305.X86_64.lea_word_effect, one_effect,
      step_mov_reg_imm, step_add_reg_reg] <;>
    constructor <;>
    simp (config := {decide := true}) [CallSite.first, CallSite.second, CallSite.third,
      CallSite.offset, CallSite.start, live, Regs.get_set_ne, Regs.get_set_same,
      BitVec.add_assoc]
  · cases adx <;> rfl
  · have ones (w : Val) : w &&& 18446744073709551615#64 = w := BitVec.and_allOnes
    simp [ones, Cpu.getReg, Value.trunc, Value.writeView, Size.mask, Flags.addResult,
      Regs.get_set_same, Regs.get_set_ne, BitVec.add_comm]

#print axioms argument_shapes
#print axioms prepare_effect

end Crypto.BlsSimpleSwu.X86_64
