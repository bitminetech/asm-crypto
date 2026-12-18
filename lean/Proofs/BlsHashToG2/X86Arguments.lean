import Proofs.BlsHashToG2.X86Capture
import Proofs.Poly1305.X86MacFragments
import Proofs.Poly1305.X86AeadCode

set_option maxRecDepth 30000
set_option maxHeartbeats 16000000
namespace Crypto.BlsHashToG2.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (leaWord move move_effect)

inductive CallSite where
  | point | affine | x0 | x1 | y0 | y1

def CallSite.offset : CallSite → Nat
  | .point => 74
  | .affine => 197
  | .x0 => 210
  | .x1 => 224
  | .y0 => 238
  | .y1 => 258

def CallSite.start : CallSite → Nat
  | .point => 53
  | .affine => 186
  | .x0 => 202
  | .x1 => 215
  | .y0 => 229
  | .y1 => 243

def CallSite.index : CallSite → Nat
  | .point => 16
  | .affine => 52
  | .x0 => 55
  | .x1 => 58
  | .y0 => 61
  | .y1 => 64

def CallSite.delta (adx : Bool) : CallSite → Int
  | .point => if adx then x86ShaPointDelta else x86PointDelta
  | .affine => if adx then x86ShaAffineDelta else x86AffineDelta
  | .x0 => if adx then x86ShaEncodeDelta else x86EncodeDelta
  | .x1 => if adx then x86ShaEncodeDelta else x86EncodeDelta
  | .y0 => if adx then x86ShaEncodeDelta else x86EncodeDelta
  | .y1 => if adx then x86ShaEncodeDelta else x86EncodeDelta

def CallSite.call (site : CallSite) (adx : Bool) : Instr :=
  ⟨.call (.rel (BitVec.ofInt 64 (site.delta adx - site.offset - 5))), 5⟩

def CallSite.arguments (_adx : Bool) : CallSite → List Instr
  | .point => [leaWord .r14 .r12 8 5, move .rdi .rbx, move .rsi .rbp,
      move .rdx .r14, leaWord .rcx .r14 1416 7]
  | .affine => [leaWord .rdi .r14 1416 7, leaWord .rsi .rsp 0 4]
  | .x0 => [leaWord .rdi .rsp 0 4, leaWord .rsi .r13 0 4]
  | .x1 => [leaWord .rdi .rsp 48 5, leaWord .rsi .r13 48 4]
  | .y0 => [leaWord .rdi .rsp 96 5, leaWord .rsi .r13 96 4]
  | .y1 => [leaWord .rdi .rsp 144 8, leaWord .rsi .r13 144 7]

theorem argument_shapes (adx : Bool) (site : CallSite) :
    ((code adx).drop site.index).take (site.arguments adx).length = site.arguments adx ∧
      (((instructions adx).take site.index).map Array.size).sum = site.start ∧
      (((instructions adx).take (site.index + (site.arguments adx).length)).map Array.size).sum = site.offset := by
  cases adx <;> cases site <;> decide +kernel

def CallSite.first : CallSite → Cpu → Val
  | .point => fun s => s.regs.get .rbx
  | .affine => fun s => s.regs.get .r14 + 1416
  | .x0 => fun s => s.regs.get .rsp + 0
  | .x1 => fun s => s.regs.get .rsp + 48
  | .y0 => fun s => s.regs.get .rsp + 96
  | .y1 => fun s => s.regs.get .rsp + 144

def CallSite.second : CallSite → Cpu → Val
  | .point => fun s => s.regs.get .rbp
  | .affine => fun s => s.regs.get .rsp
  | .x0 => fun s => s.regs.get .r13 + 0
  | .x1 => fun s => s.regs.get .r13 + 48
  | .y0 => fun s => s.regs.get .r13 + 96
  | .y1 => fun s => s.regs.get .r13 + 144

def CallSite.third : CallSite → Cpu → Val
  | .point => fun s => s.regs.get .r12 + 8
  | .affine => fun s => s.regs.get .rdx
  | .x0 => fun s => s.regs.get .rdx
  | .x1 => fun s => s.regs.get .rdx
  | .y0 => fun s => s.regs.get .rdx
  | .y1 => fun s => s.regs.get .rdx

def CallSite.fourth : CallSite → Cpu → Val
  | .point => fun s => s.regs.get .r12 + 8 + 1416
  | .affine => fun s => s.regs.get .rcx
  | .x0 => fun s => s.regs.get .rcx
  | .x1 => fun s => s.regs.get .rcx
  | .y0 => fun s => s.regs.get .rcx
  | .y1 => fun s => s.regs.get .rcx

def CallSite.slot : CallSite → Cpu → Val
  | .point => fun s => s.regs.get .r12 + 8
  | .affine => fun s => s.regs.get .r14
  | .x0 => fun s => s.regs.get .r14
  | .x1 => fun s => s.regs.get .r14
  | .y0 => fun s => s.regs.get .r14
  | .y1 => fun s => s.regs.get .r14

structure Prepared (adx : Bool) (site : CallSite) (s t : Cpu) : Prop where
  first : t.regs.get .rdi = site.first s
  second : t.regs.get .rsi = site.second s
  third : t.regs.get .rdx = site.third s
  fourth : t.regs.get .rcx = site.fourth s
  slot : t.regs.get .r14 = site.slot s
  point : t.regs.get .r13 = s.regs.get .r13
  stack : t.regs.get .rsp = s.regs.get .rsp
  memory : t.mem = s.mem
  live : t.ms = none
  pc : t.rip = s.rip + BitVec.ofNat 64 (site.offset - site.start)

theorem prepare_effect (adx : Bool) (site : CallSite) (s : Cpu) (live : s.ms = none) :
    Prepared adx site s (execute (site.arguments adx) s) := by
  cases site <;>
    simp (disch := exact live) only [CallSite.arguments, execute,
      List.foldl_cons, List.foldl_nil, Crypto.Poly1305.X86_64.lea_word_effect, move_effect] <;>
    constructor <;>
    simp (config := {decide := true}) [CallSite.first, CallSite.second, CallSite.third,
      CallSite.fourth, CallSite.slot,
      CallSite.offset, CallSite.start, live, Regs.get_set_ne, Regs.get_set_same,
      BitVec.add_assoc]
#print axioms argument_shapes
#print axioms prepare_effect

end Crypto.BlsHashToG2.X86_64
