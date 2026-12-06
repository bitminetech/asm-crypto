import Proofs.SHA512OneShot.X86FinalClear
import Proofs.SHA512OneShot.X86UpdateBlocks
import Proofs.Poly1305.X86MacFragments

namespace Crypto.SHA512OneShot.X86_64

open X86
open Crypto.Reference.SHA512Block (Block compress)
open Crypto.Reference.SHA512Digest (stateWords_injective)
open Crypto.Poly1305.X86_64 (move immediate move_effect immediate_effect)
open Crypto.X86_64 (byteView_read64 byteView_write64 read64_write64)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256.X86_64 (store64_outside)
open Crypto.ARM64.Imported (write64_cells_outside)
open Crypto.SHA512Block.X86_64 (finalOnlyOneBlock finalCompressArgs finalCompressCall inputHash hashAddress)

def chooseLength (s : Cpu) := run finalOnlyOneBlock s
def extraEntry (s : Cpu) := step extraBlockCall (run finalCompressArgs (chooseLength s))
def extraReturned (s : Cpu) := runCompressor 1 (extraEntry s)
def afterClearIndex (s : Cpu) := step clearIndex (extraReturned s)
def readyLength (s : Cpu) (n : Nat) :=
  if n < 112 then chooseLength s else clearPrefix (afterClearIndex s) 14

structure FinalArgsView (s out : Cpu) : Prop where
  hash : out.regs.get .rdi = s.regs.get .rbx
  buffer : out.regs.get .rsi = s.regs.get .r12
  one : out.regs.get .rdx = 1#64
  ptr : out.regs.get .r12 = s.regs.get .r12
  context : out.regs.get .rbx = s.regs.get .rbx
  result : out.regs.get .rbp = s.regs.get .rbp
  stack : out.regs.get .rsp = s.regs.get .rsp
  memory : out.mem = s.mem
  cursor : out.rip = s.rip + 11#64
  live : out.ms = none

theorem finalArgs_effect (s : Cpu) (live : s.ms = none) : FinalArgsView s (run finalCompressArgs s) := by
  let rdi := step (move .rdi .rbx) s
  let rsi := step (move .rsi .r12) rdi
  let out := step (immediate .rdx 1#64) rsi
  have first := move_effect s .rdi .rbx live
  have second := move_effect rdi .rsi .r12 (by rw [show rdi = _ from first]; exact live)
  have last := immediate_effect rsi .rdx 1#64 (by decide) (by rw [show rsi = _ from second, show rdi = _ from first]; exact live)
  change FinalArgsView s out
  rw [show out = _ from last, show rsi = _ from second, show rdi = _ from first]
  constructor <;> simp [Regs.get_set_same, Regs.get_set_ne, Ne.symm, live, BitVec.add_assoc]

structure FinalCallView (s out : Cpu) (disp : Val) : Prop where
  hash : out.regs.get .rdi = s.regs.get .rbx
  buffer : out.regs.get .rsi = s.regs.get .r12
  one : out.regs.get .rdx = 1#64
  ptr : out.regs.get .r12 = s.regs.get .r12
  context : out.regs.get .rbx = s.regs.get .rbx
  result : out.regs.get .rbp = s.regs.get .rbp
  stack : out.regs.get .rsp = s.regs.get .rsp - 8#64
  memory : out.mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64) (s.rip + 16#64)
  cursor : out.rip = s.rip + 16#64 + disp
  live : out.ms = none

theorem finalCall_effect (s : Cpu) (disp : Val) (live : s.ms = none)
    (onCode : canonical (s.rip + 16#64 + disp) = true) :
    FinalCallView s (step ⟨.call (.rel disp), 5⟩ (run finalCompressArgs s)) disp := by
  let passed := run finalCompressArgs s
  have args := finalArgs_effect s live
  have ret : (run finalCompressArgs s).rip + 5#64 = s.rip + 16#64 := by
    rw [args.cursor, BitVec.add_assoc]
    rfl
  change FinalCallView s (step ⟨.call (.rel disp), 5⟩ passed) disp
  rw [step_call_rel _ args.live (by rw [ret]; exact onCode)]
  constructor <;> simp [args.hash, args.buffer, args.one, args.ptr, args.context, args.result, args.stack, args.memory,
    args.live, ret, Regs.get_set_ne, Regs.get_set_same]

theorem clearIndex_data (s : Cpu) (live : s.ms = none) :
    step clearIndex s = {s with
      regs := s.regs.set .rcx 0#64
      rip := s.rip + 2#64
      flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor + 1}} := by
  rw [clearIndex, step_xor_reg_reg _ _ _ live]
  simp [Value.writeView, Value.trunc]

structure OptionalInput (s : Cpu) (count : Val) (first : Block) : Prop where
  live : s.ms = none
  len : s.mem.readSize .q (s.regs.get .rbx + 64#64) = count
  short : (count &&& 127#64).toNat < 112 → canonical (s.rip + 50#64) = true
  linked : 112 ≤ (count &&& 127#64).toNat → canonical (s.rip + 213#64) = true
  compressed : 112 ≤ (count &&& 127#64).toNat → CompressorInput (extraEntry s) [first]
  clear : 112 ≤ (count &&& 127#64).toNat → canonical (s.rip + 32#64) = true

structure OptionalResult (s out : Cpu) : Prop where
  cursor : out.rip = s.rip + 50#64
  stack : out.regs.get .rsp = s.regs.get .rsp
  output : out.regs.get .rbp = s.regs.get .rbp
  context : out.regs.get .rbx = s.regs.get .rbx
  buffer : out.regs.get .r12 = s.regs.get .r12
  live : out.ms = none

attribute [local irreducible] runCompressor

set_option maxRecDepth 8192 in
theorem readyLength_result (s : Cpu) (count : Val) (first : Block) (ready : OptionalInput s count first) :
    OptionalResult s (readyLength s (count &&& 127#64).toNat) := by
  let n := (count &&& 127#64).toNat
  let branch := chooseLength s
  have decision := padBranch_effect s count ready.live ready.len ready.short
  by_cases small : n < 112
  · rw [readyLength, if_pos small]
    exact ⟨decision.cursor.trans (by rw [if_pos small]), decision.stack, decision.output, decision.context,
      decision.buffer, decision.live⟩
  · rw [readyLength, if_neg small]
    have long := Nat.le_of_not_gt small
    let entry := extraEntry s
    let result := extraReturned s
    let selected := afterClearIndex s
    have pc : branch.rip = s.rip + 14#64 := decision.cursor.trans (by rw [if_neg small])
    have launch := finalCall_effect branch 183#64 decision.live (by
      rw [pc, BitVec.add_assoc, BitVec.add_assoc]
      exact ready.linked long)
    have core := runCompressor_result entry [first] (ready.compressed long)
    have live : result.ms = none := core.live
    have zeroed := clearIndex_data result live
    have before : result.rip = s.rip + 30#64 := by
      rw [show result.rip = _ from core.cursor, show entry.mem = _ from launch.memory,
        show entry.regs.get .rsp = _ from launch.stack, read64_write64, pc, BitVec.add_assoc]
      rfl
    have start : selected.rip = s.rip + 32#64 := by
      rw [show selected = _ from zeroed, before, BitVec.add_assoc]
      rfl
    have canBranch : canonical selected.rip = true := by rw [start]; exact ready.clear long
    have init : selected.regs.get .rcx = 0#64 := by rw [show selected = _ from zeroed, Regs.get_set_same]
    have active : selected.ms = none := by rw [show selected = _ from zeroed]; exact live
    have clear := clearPrefix_effect selected init active canBranch 14 (by decide)
    have stack : result.regs.get .rsp = s.regs.get .rsp := by
      rw [show result.regs.get .rsp = _ from core.stack, show entry.regs.get .rsp = _ from launch.stack,
        BitVec.sub_add_cancel]
      exact decision.stack
    have context : result.regs.get .rbx = s.regs.get .rbx := (core.saved 0).trans (launch.context.trans decision.context)
    have output : result.regs.get .rbp = s.regs.get .rbp := (core.saved 1).trans (launch.result.trans decision.output)
    have buf : result.regs.get .r12 = s.regs.get .r12 := (core.saved 2).trans (launch.ptr.trans decision.buffer)
    have keeps (r : GPR) (different : r ≠ .rcx) : (clearPrefix selected 14).regs.get r = result.regs.get r := by
      rw [clear.regs _ different, show selected = _ from zeroed]
      exact Regs.get_set_ne _ _ _ _ (Ne.symm different)
    refine ⟨?_, (keeps _ (by decide)).trans stack, (keeps _ (by decide)).trans output,
      (keeps _ (by decide)).trans context, (keeps _ (by decide)).trans buf, clear.live⟩
    rw [clear.cursor, if_pos rfl, start, BitVec.add_assoc]
    rfl

end Crypto.SHA512OneShot.X86_64
