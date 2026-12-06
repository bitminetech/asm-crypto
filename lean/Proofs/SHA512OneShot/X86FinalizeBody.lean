import Proofs.SHA512OneShot.X86FinalizationHash
import Proofs.SHA512OneShot.X86PadBlock

namespace Crypto.SHA512OneShot.X86_64

open X86
open Crypto.Reference.SHA512Block (Block State compress)
open Crypto.Reference.SHA512Digest (tailCount stateWords_injective)
open Crypto.SHA512Block.X86_64 (zeroPrefix zeroTest_effect zeroIteration zeroIteration_keepsReg
  inputHash digestAddress)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

private theorem zeroPrefix_keeps (s : Cpu) (first : Nat) (ready : ZeroInput s first)
    (n : Nat) (fits : first + n ≤ 128) (r : GPR) (other : r ≠ .rcx) :
    (zeroPrefix s n).regs.get r = s.regs.get r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let before := zeroPrefix s n
    have state := zeroPrefix_effect s first ready n (by omega)
    have inside : (before.regs.get .rcx).toNat < 128 := by
      rw [show before.regs.get .rcx = _ from state.index, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    have keeps := zeroIteration_keepsReg before state.live inside
      (by rw [show before.rip = _ from state.pc]; exact ready.head)
      (by rw [show before.rip = _ from state.pc]; exact ready.tail) r other
    exact keeps.trans (ih (by omega))

structure PadRegisters (s out : Cpu) : Prop where
  stack : out.regs.get .rsp = s.regs.get .rsp
  context : out.regs.get .rbx = s.regs.get .rdi
  buffer : out.regs.get .r12 = s.regs.get .rdi + 72#64
  output : out.regs.get .rbp = s.regs.get .rsi
  live : out.ms = none

theorem pad_registers (s : Cpu) (count : Val) (ready : PadInput s count) :
    PadRegisters s (padBlock s (count.toNat % 128)) := by
  let n := count.toNat % 128
  let m := padMark s
  let out := padBlock s n
  have fits : n < 128 := Nat.mod_lt _ (by decide)
  have marked := mark_effect s count ready.live ready.countValue
  have low : count &&& 127#64 = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    rw [tailCount, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2^64)]
  have input : ZeroInput m (n+1) := by
    refine ⟨?_, marked.live, ?_, ?_⟩
    · rw [show m.regs.get .rcx = _ from marked.index, low, BitVec.ofNat_add]
    · rw [show m.rip = _ from marked.cursor]
      exact ready.loop
    · rw [show m.rip = _ from marked.cursor, BitVec.add_assoc]
      exact ready.exit
  let before := zeroPrefix m (128 - (n+1))
  have prefixState := zeroPrefix_effect m (n+1) input (128 - (n+1)) (by omega)
  have ending := zeroTest_effect before prefixState.live (by rw [show before.rip = _ from prefixState.pc]; exact input.tail)
  have keeps (r : GPR) (other : r ≠ .rcx) : out.regs.get r = m.regs.get r := by
    rw [show out.regs = _ from ending.regs]
    exact zeroPrefix_keeps m (n+1) input (128 - (n+1)) (by omega) r other
  exact ⟨(keeps _ (by decide)).trans marked.stack, (keeps _ (by decide)).trans marked.context,
    (keeps _ (by decide)).trans marked.buffer, (keeps _ (by decide)).trans marked.output, ending.live⟩

def finalPrepared (s : Cpu) (count : Val) :=
  readyLength (padBlock s (count.toNat % 128)) (count &&& 127#64).toNat

def finalBody (s : Cpu) (count : Val) := finalDigest (finalPrepared s count)

def finalCompression (count : Val) (first last : Block) (h : State) :=
  compress last (if count.toNat % 128 < 112 then h else compress first h)

structure FinalBodyInput (s : Cpu) (count : Val) (first last : Block) : Prop where
  padding : PadInput s count
  optional : OptionalHashInput (padBlock s (count.toNat % 128)) count first
  lastBlock : FinalDigestInput (finalPrepared s count) count last
  lengthSeparate : ∀ i j : Fin 8,
    let p := digestAddress (finalPrepared s count) i.val + BitVec.ofNat 64 j.val
    8 ≤ (p - ((finalPrepared s count).regs.get .r12 + 112#64)).toNat ∧
    8 ≤ (p - ((finalPrepared s count).regs.get .r12 + 120#64)).toNat ∧
    8 ≤ (p - ((finalPrepared s count).regs.get .rsp - 8#64)).toNat

structure FinalBodyResult (s out : Cpu) (count : Val) (first last : Block) : Prop where
  stack : out.regs.get .rsp = s.regs.get .rsp
  cursor : out.rip = s.rip + 229#64
  live : out.ms = none
  digest : ∀ i : Fin 64, out.mem.read (s.regs.get .rsi + BitVec.ofNat 64 i.val) =
    (finalCompression count first last (inputHash s)).bytes[i.val].toBitVec

private theorem pad_hash (s : Cpu) (count : Val) (ready : PadInput s count) :
    finalHash (padBlock s (count.toNat % 128)) = inputHash s := by
  let padded := padBlock s (count.toNat % 128)
  have access := padBlock_result s count ready
  have regs := pad_registers s count ready
  apply stateWords_injective
  apply Vector.ext
  intro k fits
  let i : Fin 8 := ⟨k, fits⟩
  change (finalHash padded).words.get i = (inputHash s).words.get i
  have a : (finalHash padded).words.get i =
      padded.mem.readSize .q (s.regs.get .rdi + BitVec.ofNat 64 (8 * i.val)) := by
    rw [finalHash_word, digestAddress, show padded.regs.get .rbx = _ from regs.context]
  have b : (inputHash s).words.get i =
      s.mem.readSize .q (s.regs.get .rdi + BitVec.ofNat 64 (8 * i.val)) := inputHash_word s i
  rw [a, b, byteView_read64, byteView_read64]
  apply read64_eq_of_cells
  intro j
  have outside : 128 ≤ (s.regs.get .rdi + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val -
      (s.regs.get .rdi + 72#64)).toNat := by
    rw [BitVec.add_assoc, ← BitVec.sub_sub, BitVec.add_comm (s.regs.get .rdi), BitVec.add_sub_cancel]
    exact (show ∀ i j : Fin 8, 128 ≤ (BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val - 72#64).toNat
      by decide +kernel) i j
  have same := access.outside _ outside
  simpa only [byteView, Arm64.Memory.ofFn] using congrArg (fun b => some (none, b)) same

set_option maxRecDepth 8192 in
theorem finalBody_result (s : Cpu) (count : Val) (first last : Block) (ready : FinalBodyInput s count first last) :
    FinalBodyResult s (finalBody s count) count first last := by
  let pad := padBlock s (count.toNat % 128)
  let staged := finalPrepared s count
  have marker := padBlock_result s count ready.padding
  have regs := pad_registers s count ready.padding
  have branch : OptionalResult pad staged := readyLength_result pad count first ready.optional.operands
  have final := finalDigest_result staged count last ready.lastBlock
  have present : inputHash (lastEntry staged) = finalHash staged := by
    apply stateWords_injective
    apply Vector.ext
    intro k hk
    let i : Fin 8 := ⟨k, hk⟩
    change (inputHash (lastEntry staged)).words.get i = (finalHash staged).words.get i
    have word := lastEntry_hash staged count last ready.lastBlock ready.lengthSeparate i
    exact word.trans (finalHash_word staged i).symm
  have hash := readyLength_hash pad count first ready.optional
  have digestHash : compress last (inputHash (lastEntry staged)) = finalCompression count first last (inputHash s) := by
    rw [present, show finalHash staged = _ from hash, pad_hash s count ready.padding, tailCount, finalCompression]
  refine ⟨final.stack.trans (branch.stack.trans regs.stack), ?_, final.live, ?_⟩
  · rw [show (finalBody s count).rip = _ from final.cursor, branch.cursor,
      show pad.rip = _ from marker.cursor, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · intro i
    have bytes := final.digest i
    rw [branch.output, regs.output, digestHash] at bytes
    exact bytes

end Crypto.SHA512OneShot.X86_64
