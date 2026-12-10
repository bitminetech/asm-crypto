import Proofs.BlsG1Mul.X86ADXBlocks

namespace Crypto.BlsG1Mul.Standard.X86_64.ADX

open X86

def pointSlot : Ea := {base := some .rsp, index := some .r8, disp := 144}
def inputSlot : Ea := {base := some .rbp, index := some .r8}

theorem select_exact :
    selectRound = [
      ⟨.mov .q (.reg .rdx) (.mem pointSlot), 8⟩,
      ⟨.mov .q (.reg .rcx) (.mem inputSlot), 5⟩,
      ⟨.bin .xor .q (.reg .rcx) (.reg .rdx), 3⟩,
      ⟨.bin .and .q (.reg .rcx) (.reg .rax), 3⟩,
      ⟨.bin .xor .q (.reg .rdx) (.reg .rcx), 3⟩,
      ⟨.mov .q (.mem pointSlot) (.reg .rdx), 8⟩,
      ⟨.bin .add .q (.reg .r8) (.imm 8), 4⟩,
      ⟨.bin .cmp .q (.reg .r8) (.imm 144), 7⟩,
      ⟨.jcc .ne (-43#64), 2⟩] := by decide +kernel

theorem masked_word (a b : BitVec 64) (bit : Bool) :
    a ^^^ ((a ^^^ b) &&& (if bit then -1#64 else 0#64)) =
      if bit then b else a := by
  cases bit with
  | false => simp
  | true =>
    change a ^^^ ((a ^^^ b) &&& BitVec.allOnes 64) = b
    rw [BitVec.and_allOnes, ← BitVec.xor_assoc, BitVec.xor_self]
    simp


#print axioms select_exact
#print axioms masked_word
end Crypto.BlsG1Mul.Standard.X86_64.ADX
