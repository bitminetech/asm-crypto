import Proofs.BlsG1Uncompress.X86StandardLayout
import Proofs.BlsG1Uncompress.X86ADXParserFamily

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64.FieldReplay (decodeAt)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (leaWord lea_word_effect)

inductive AfterCubeSite where
  | add | sqrt | sign
  deriving DecidableEq

def AfterCubeSite.site : AfterCubeSite → CallSite
  | .add => .add
  | .sqrt => .sqrt
  | .sign => .sign

def AfterCubeSite.args : AfterCubeSite → List Instr
  | .add => standardAddArgs
  | .sqrt => standardSqrtArgs
  | .sign => standardSignArgs

def AfterCubeSite.argsOffset : AfterCubeSite → Nat
  | .add => 0x1c6
  | .sqrt => 0x1e2
  | .sign => 0x1fd

def AfterCubeSite.call (s : AfterCubeSite) := s.site.call

theorem after_cube_call_decodes (s : AfterCubeSite) :
    decodeAt decodeChunk x86Instructions s.site.offset = some s.call ∧
    decodeAt decodeChunk Crypto.BlsG1Uncompress.ADX.x86Instructions s.site.offset = some s.call := by
  cases s <;> decide +kernel

structure BinaryPrepared (initial ready : Cpu) (left right length : Val) : Prop where
  operandA : ready.regs.get .rdi = initial.regs.get .rsp + left
  operandB : ready.regs.get .rsi = initial.regs.get .rsp + right
  rbp : ready.regs.get .rbp = initial.regs.get .rbp
  r12 : ready.regs.get .r12 = initial.regs.get .r12
  stack : ready.regs.get .rsp = initial.regs.get .rsp
  memory : ready.mem = initial.mem
  live : ready.ms = none
  pc : ready.rip = initial.rip + length

theorem sqrt_prepared (s : Cpu) (live : s.ms = none) :
    BinaryPrepared s (execute standardSqrtArgs s) 144 48 13 := by
  simp only [standardSqrtArgs, execute, List.foldl_cons, List.foldl_nil]
  rw [lea_word_effect _ _ _ _ _ live, lea_word_effect _ _ _ _ _ (by exact live)]
  constructor <;> simp (config := {decide := true}) [Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, live]

theorem sign_prepared (s : Cpu) (live : s.ms = none) :
    BinaryPrepared s (execute standardSignArgs s) 48 192 13 := by
  simp only [standardSignArgs, execute, List.foldl_cons, List.foldl_nil]
  rw [lea_word_effect _ _ _ _ _ live, lea_word_effect _ _ _ _ _ (by exact live)]
  constructor <;> simp (config := {decide := true}) [Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, live]

theorem add_prepared (base : Val) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = base + 0x1c6#64) :
    let ready := execute standardAddArgs s
    ready.regs.get .rdi = s.regs.get .rsp + 48#64 ∧
    ready.regs.get .rsi = base + BitVec.ofNat 64 x86FourDelta ∧
    ready.regs.get .rdx = s.regs.get .rsp + 144#64 ∧
    ready.regs.get .rsp = s.regs.get .rsp ∧
    ready.mem = s.mem ∧ ready.ms = none ∧ ready.rip = base + 0x1dd#64 ∧
    ready.regs.get .rbp = s.regs.get .rbp ∧ ready.regs.get .r12 = s.regs.get .r12 := by
  let first := step (leaWord .rdi .rsp 48 8) s
  let second := step standardFour first
  have firstEq := lea_word_effect s .rdi .rsp 48 8 live
  have firstLive : first.ms = none := by rw [show first = _ from firstEq]; exact live
  have firstPC : first.rip = base + 0x1ce#64 := by rw [show first = _ from firstEq, pc, BitVec.add_assoc]; rfl
  have secondEq : second = {first with regs := first.regs.set .rsi (first.rip + 7#64 +
      BitVec.ofNat 64 (x86FourDelta - 0x1ce - 7)), rip := first.rip + 7#64} := by
    simp [second, standardFour, step, Cpu.stopped, firstLive, Ea.offset,
      Cpu.setReg, Cpu.setRip, BitVec.add_assoc]
  have four := (standard_four_effect base first firstLive firstPC).1
  have secondLive : second.ms = none := by rw [secondEq]; exact firstLive
  dsimp only
  rw [show execute standardAddArgs s = step (leaWord .rdx .rsp 144 8) second from rfl]
  rw [lea_word_effect second .rdx .rsp 144 8 secondLive]
  refine ⟨?_, ?_, ?_, ?_, ?_, secondLive, ?_, ?_, ?_⟩
  · rw [secondEq, show first = _ from firstEq]
    simp (config := {decide := true}) [Regs.get_set_same, Regs.get_set_ne]
  · simpa (config := {decide := true}) only [Regs.get_set_ne] using four
  · rw [secondEq, show first = _ from firstEq]
    simp (config := {decide := true}) [Regs.get_set_same, Regs.get_set_ne]
  · rw [secondEq, show first = _ from firstEq]
    simp (config := {decide := true}) [Regs.get_set_same, Regs.get_set_ne]
  · rw [secondEq, show first = _ from firstEq]
  · rw [secondEq, firstPC]; change (base + 462#64 + 7#64 + 8#64) = _; bv_omega
  all_goals
    rw [secondEq, show first = _ from firstEq]
    simp (config := {decide := true}) [Regs.get_set_ne]

end Crypto.BlsG1Uncompress.X86_64
