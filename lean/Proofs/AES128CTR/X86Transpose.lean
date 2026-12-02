import Proofs.AES128CTR.X86Code
import Proofs.AES128CTR.Transpose
import Proofs.Poly1305.X86MacFragments

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (move move_effect)

def transposeRegister (i : Fin 8) : GPR := (#v[.r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] : Vector GPR 8)[i]

def swapDistance (phase : Fin 3) : BitVec 8 := (#v[7#8, 14#8, 28#8])[phase]
def swapMask (phase : Fin 3) : Val := (#v[0x00AA00AA00AA00AA#64, 0x0000CCCC0000CCCC#64, 0x00000000F0F0F0F0#64])[phase]

def bitSwapOffset (i : Fin 8) (phase : Fin 3) : Nat := 0x174 + 81 * i.val + 27 * phase.val
def bitMaskOffset (phase : Fin 3) : Nat := literalsOffset + 48 + 8 * phase.val

def maskOperand (disp : Val) : Operand := .mem {ripRel := true, disp := disp}
def bitXor (dst src : GPR) : Instr := ⟨.bin .xor .q (.reg dst) (.reg src), 3⟩
def bitShift (k : ShiftKind) (distance : BitVec 8) : Instr := ⟨.shift k .q (.reg .rax) (.imm8 distance), 4⟩
def maskAnd (disp : Val) : Instr := ⟨.bin .and .q (.reg .rax) (maskOperand disp), 7⟩

def swapMove (left right : GPR) (distance : BitVec 8) (disp : Val) : List Instr :=
  [move .rax left, bitShift .shr distance, bitXor .rax right, maskAnd disp,
    bitXor right .rax, bitShift .shl distance, bitXor left .rax]

def maskDisplacement (i : Fin 8) (phase : Fin 3) : Val :=
  BitVec.ofNat 64 (bitMaskOffset phase - (bitsliceOffset + bitSwapOffset i phase + 17))

def bitSwapCode (i : Fin 8) (phase : Fin 3) : List Instr :=
  swapMove (transposeRegister i) (transposeRegister i) (swapDistance phase) (maskDisplacement i phase)

set_option maxRecDepth 8192 in
theorem bit_swap_bound (i : Fin 8) (phase : Fin 3) :
    ((bitsliceInstructions.drop (98 + 21 * i.val + 7 * phase.val)).take 7).mapM decodeChunk = some (bitSwapCode i phase) ∧
    (BitVec.ofNat 64 (bitsliceOffset + bitSwapOffset i phase + 17)) + maskDisplacement i phase =
      BitVec.ofNat 64 (bitMaskOffset phase) := by
  fin_cases i <;> fin_cases phase <;> decide +kernel

theorem bit_mask_bound (phase : Fin 3) :
    (List.range 8).foldl (fun word i => word ||| ((literals[48 + 8 * phase.val + i]?.getD 0).toBitVec.zeroExtend 64 <<< (8 * i)))
      (0#64) = swapMask phase := by
  fin_cases phase <;> decide +kernel

private theorem bit_swap_effect (s : Cpu) (word : GPR) (distance : BitVec 8) (disp : Val)
    (other : word ≠ .rax) (nonzero : Flags.shiftCount .q distance ≠ 0) (live : s.ms = none) :
    let out := execute (swapMove word word distance disp) s
    out.regs.get word = swapWithin (s.regs.get word) (s.mem.readSize .q (s.rip + 17#64 + disp)) (Flags.shiftCount .q distance) ∧
      (∀ r, r ≠ .rax → r ≠ word → out.regs.get r = s.regs.get r) ∧
      out.mem = s.mem ∧ out.rip = s.rip + 27#64 ∧ out.ms = none := by
  have scratch : GPR.rax ≠ word := other.symm
  simp only [swapMove, execute, List.foldl_cons, List.foldl_nil, bitShift, bitXor, maskAnd]
  rw [move_effect s .rax word live]
  rw [step_shift_reg_nonzero .shr .q .rax distance] <;> try first | exact live | exact nonzero
  rw [step_xor_reg_reg .q .rax word] <;> try exact live
  rw [step_and_reg_op .q .rax false (maskOperand disp)] <;> try first | exact live | rfl
  simp (disch := first | exact live | exact nonzero) only [step_xor_reg_reg, step_shift_reg_nonzero]
  simp only [maskOperand, Cpu.readOperand, Cpu.readMem,
    Cpu.getReg, Ea.addr, Ea.offset, Value.writeView_q, Value.trunc_q, Regs.get_set_same,
    BitVec.add_assoc, BitVec.reduceAdd]
  constructor
  · have keepWord (regs : Regs) (value : Val) := Regs.get_set_ne regs .rax word value scratch
    have keepScratch (regs : Regs) (value : Val) := Regs.get_set_ne regs word .rax value other
    simp only [swapWithin, keepWord, keepScratch, Regs.get_set_same, Bool.false_eq_true, if_false, if_true]
    ac_rfl
  · refine ⟨?_, trivial, trivial, live⟩
    intro r temp source
    have keepTemp (regs : Regs) (value : Val) := Regs.get_set_ne regs .rax r value temp.symm
    have keepSource (regs : Regs) (value : Val) := Regs.get_set_ne regs word r value source.symm
    simp only [keepTemp, keepSource]

theorem native_bit_swap_effect (s : Cpu) (base : Val) (i : Fin 8) (phase : Fin 3) (live : s.ms = none)
    (position : s.rip = base + BitVec.ofNat 64 (bitsliceOffset + bitSwapOffset i phase))
    (mask : s.mem.readSize .q (base + BitVec.ofNat 64 (bitMaskOffset phase)) = swapMask phase) :
    let out := execute (bitSwapCode i phase) s
    out.regs.get (transposeRegister i) = swapWithin (s.regs.get (transposeRegister i)) (swapMask phase) (swapDistance phase).toNat ∧
      (∀ r, r ≠ .rax → r ≠ transposeRegister i → out.regs.get r = s.regs.get r) ∧
      out.mem = s.mem ∧ out.rip = s.rip + 27#64 ∧ out.ms = none := by
  have counts (j : Fin 3) : Flags.shiftCount .q (swapDistance j) ≠ 0 ∧
      Flags.shiftCount .q (swapDistance j) = (swapDistance j).toNat := by
    fin_cases j <;> decide +kernel
  have temp : ∀ j : Fin 8, transposeRegister j ≠ .rax := by decide +kernel
  have address : s.rip + 17#64 + maskDisplacement i phase = base + BitVec.ofNat 64 (bitMaskOffset phase) := by
    rw [position, BitVec.add_assoc base, BitVec.add_assoc base, show 17#64 = BitVec.ofNat 64 17 from rfl,
      ← BitVec.ofNat_add, (bit_swap_bound i phase).2]
  have result := bit_swap_effect s (transposeRegister i) (swapDistance phase) (maskDisplacement i phase) (temp i) (counts phase).1 live
  simpa only [address, mask, (counts phase).2, bitSwapCode] using result

def transposeWordCode (i : Fin 8) : List Instr := bitSwapCode i 0 ++ bitSwapCode i 1 ++ bitSwapCode i 2

private theorem next_swap_address (base : Val) (i : Fin 8) (phase : Fin 2) :
    (base + BitVec.ofNat 64 (bitsliceOffset + bitSwapOffset i ⟨phase.val, by omega⟩)) + 27#64 =
      base + BitVec.ofNat 64 (bitsliceOffset + bitSwapOffset i ⟨phase.val + 1, by omega⟩) := by
  rw [BitVec.add_assoc, show 27#64 = BitVec.ofNat 64 27 from rfl, ← BitVec.ofNat_add]
  congr 2

theorem transpose_word_effect (s : Cpu) (base : Val) (i : Fin 8) (live : s.ms = none)
    (position : s.rip = base + BitVec.ofNat 64 (bitsliceOffset + bitSwapOffset i 0))
    (masks : ∀ j : Fin 3, s.mem.readSize .q (base + BitVec.ofNat 64 (bitMaskOffset j)) = swapMask j) :
    let out := execute (transposeWordCode i) s
    out.regs.get (transposeRegister i) = transposeBits (s.regs.get (transposeRegister i)) ∧
      (∀ r, r ≠ .rax → r ≠ transposeRegister i → out.regs.get r = s.regs.get r) ∧
      out.mem = s.mem ∧ out.rip = s.rip + 81#64 ∧ out.ms = none := by
  let first := execute (bitSwapCode i 0) s
  let second := execute (bitSwapCode i 1) first
  let third := execute (bitSwapCode i 2) second
  obtain ⟨firstValue, firstRegs, firstMem, firstPC, firstLive⟩ := native_bit_swap_effect s base i 0 live position (masks 0)
  have next : first.rip = base + BitVec.ofNat 64 (bitsliceOffset + bitSwapOffset i 1) :=
    firstPC.trans ((congrArg (· + 27#64) position).trans (next_swap_address base i 0))
  have mask1 : first.mem.readSize .q (base + BitVec.ofNat 64 (bitMaskOffset 1)) = swapMask 1 := by rw [firstMem]; exact masks 1
  obtain ⟨secondValue, secondRegs, secondMem, secondPC, secondLive⟩ := native_bit_swap_effect first base i 1 firstLive next mask1
  have last : second.rip = base + BitVec.ofNat 64 (bitsliceOffset + bitSwapOffset i 2) :=
    secondPC.trans ((congrArg (· + 27#64) next).trans (next_swap_address base i 1))
  have mask2 : second.mem.readSize .q (base + BitVec.ofNat 64 (bitMaskOffset 2)) = swapMask 2 := by
    rw [secondMem, firstMem]
    exact masks 2
  obtain ⟨thirdValue, thirdRegs, thirdMem, thirdPC, thirdLive⟩ := native_bit_swap_effect second base i 2 secondLive last mask2
  have whole : execute (transposeWordCode i) s = third := by
    simp only [transposeWordCode, execute, List.foldl_append, third, second, first]
  dsimp only
  rw [whole]
  refine ⟨?_, ?_, thirdMem.trans (secondMem.trans firstMem), ?_, thirdLive⟩
  · change third.regs.get (transposeRegister i) = _
    rw [thirdValue, secondValue, firstValue]
    rfl
  · intro r a b
    exact (thirdRegs r a b).trans ((secondRegs r a b).trans (firstRegs r a b))
  · change third.rip = _
    rw [thirdPC, secondPC, firstPC]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem byte_swap_registers (s : Cpu) (left right : GPR) (distance : BitVec 8) (disp : Val)
    (leftGeneral : left ≠ .rax) (rightGeneral : right ≠ .rax) (distinct : left ≠ right)
    (nonzero : Flags.shiftCount .q distance ≠ 0) (live : s.ms = none) :
    let out := execute (swapMove left right distance disp) s
    let n := Flags.shiftCount .q distance
    let delta := (s.regs.get right ^^^ (s.regs.get left >>> n)) &&& s.mem.readSize .q (s.rip + 17#64 + disp)
    out.regs.get left = s.regs.get left ^^^ (delta <<< n) ∧ out.regs.get right = s.regs.get right ^^^ delta ∧
      (∀ r, r ≠ .rax → r ≠ left → r ≠ right → out.regs.get r = s.regs.get r) ∧
      out.mem = s.mem ∧ out.rip = s.rip + 27#64 ∧ out.ms = none := by
  simp only [swapMove, execute, List.foldl_cons, List.foldl_nil, bitShift, bitXor, maskAnd]
  rw [move_effect s .rax left live]
  rw [step_shift_reg_nonzero .shr .q .rax distance] <;> try first | exact live | exact nonzero
  rw [step_xor_reg_reg .q .rax right] <;> try exact live
  rw [step_and_reg_op .q .rax false (maskOperand disp)] <;> try first | exact live | rfl
  simp (disch := first | exact live | exact nonzero) only [step_xor_reg_reg, step_shift_reg_nonzero]
  simp only [maskOperand, Cpu.readOperand, Cpu.readMem, Cpu.getReg, Ea.addr, Ea.offset,
    Value.writeView_q, Value.trunc_q, Regs.get_set_same, BitVec.add_assoc, BitVec.reduceAdd]
  have readLeft (regs : Regs) (value : Val) := Regs.get_set_ne regs .rax left value leftGeneral.symm
  have readRight (regs : Regs) (value : Val) := Regs.get_set_ne regs .rax right value rightGeneral.symm
  have leftKeepsRight (regs : Regs) (value : Val) := Regs.get_set_ne regs left right value distinct
  have rightKeepsLeft (regs : Regs) (value : Val) := Regs.get_set_ne regs right left value distinct.symm
  have leftKeepsTemp (regs : Regs) (value : Val) := Regs.get_set_ne regs left .rax value leftGeneral
  have rightKeepsTemp (regs : Regs) (value : Val) := Regs.get_set_ne regs right .rax value rightGeneral
  refine ⟨?_, ?_, ?_, trivial, trivial, live⟩
  · simp only [readLeft, readRight, rightKeepsLeft, rightKeepsTemp, Regs.get_set_same, Bool.false_eq_true, if_false, if_true]
    ac_rfl
  · simp only [readLeft, readRight, leftKeepsRight, Regs.get_set_same, Bool.false_eq_true, if_false, if_true]
    ac_rfl
  · intro r temp a b
    have sameScratch (regs : Regs) (value : Val) := Regs.get_set_ne regs .rax r value temp.symm
    have sameLeft (regs : Regs) (value : Val) := Regs.get_set_ne regs left r value a.symm
    have sameRight (regs : Regs) (value : Val) := Regs.get_set_ne regs right r value b.symm
    simp only [sameScratch, sameLeft, sameRight]

def byteSwapAt (i : Fin 12) : WordSwap := byteSwaps[i.val]'i.isLt
def byteMoveOffset (inverse : Bool) (i : Fin 12) : Nat := (if inverse then 0x30 else 0x405) + 27 * i.val
def byteMaskOffset (i : Fin 12) : Nat := literalsOffset + 72 + 8 * (i.val / 4)

def byteMoveDisplacement (inverse : Bool) (i : Fin 12) : Val :=
  BitVec.ofNat 64 (byteMaskOffset i - (bitsliceOffset + byteMoveOffset inverse i + 17))

def byteMoveCode (inverse : Bool) (i : Fin 12) : List Instr :=
  let swap := byteSwapAt i
  swapMove (transposeRegister swap.left) (transposeRegister swap.right) (BitVec.ofNat 8 swap.distance)
    (byteMoveDisplacement inverse i)

set_option maxRecDepth 8192 in
theorem byte_swap_bound (inverse : Bool) (i : Fin 12) :
    ((bitsliceInstructions.drop ((if inverse then 14 else 268) + 7 * i.val)).take 7).mapM decodeChunk =
      some (byteMoveCode inverse i) ∧
    BitVec.ofNat 64 (bitsliceOffset + byteMoveOffset inverse i + 17) + byteMoveDisplacement inverse i =
      BitVec.ofNat 64 (byteMaskOffset i) := by
  cases inverse <;> fin_cases i <;> decide +kernel

def transposeWords (s : Cpu) : Words := fun i => s.regs.get (transposeRegister i)

theorem byte_swap_effect (s : Cpu) (base : Val) (inverse : Bool) (i : Fin 12) (live : s.ms = none)
    (position : s.rip = base + BitVec.ofNat 64 (bitsliceOffset + byteMoveOffset inverse i))
    (mask : s.mem.readSize .q (base + BitVec.ofNat 64 (byteMaskOffset i)) = (byteSwapAt i).mask) :
    let out := execute (byteMoveCode inverse i) s
    transposeWords out = (byteSwapAt i).transform (transposeWords s) ∧
      (∀ r, r ≠ .rax → (∀ lane : Fin 8, r ≠ transposeRegister lane) → out.regs.get r = s.regs.get r) ∧
      out.mem = s.mem ∧ out.rip = s.rip + 27#64 ∧ out.ms = none := by
  let swap := byteSwapAt i
  let left := transposeRegister swap.left
  let right := transposeRegister swap.right
  let distance := BitVec.ofNat 8 swap.distance
  have general : ∀ j : Fin 8, transposeRegister j ≠ .rax := by decide +kernel
  have disjoint (j : Fin 12) : transposeRegister (byteSwapAt j).left ≠ transposeRegister (byteSwapAt j).right := by
    fin_cases j <;> decide +kernel
  have injective : ∀ a b : Fin 8, transposeRegister a = transposeRegister b → a = b := by decide +kernel
  have counts (j : Fin 12) : Flags.shiftCount .q (BitVec.ofNat 8 (byteSwapAt j).distance) ≠ 0 ∧
      Flags.shiftCount .q (BitVec.ofNat 8 (byteSwapAt j).distance) = (byteSwapAt j).distance := by
    fin_cases j <;> decide +kernel
  have address : s.rip + 17#64 + byteMoveDisplacement inverse i = base + BitVec.ofNat 64 (byteMaskOffset i) := by
    rw [position, BitVec.add_assoc base, BitVec.add_assoc base, show 17#64 = BitVec.ofNat 64 17 from rfl,
      ← BitVec.ofNat_add, (byte_swap_bound inverse i).2]
  obtain ⟨lo, hi, regs, mem, pc, status⟩ := byte_swap_registers s left right distance (byteMoveDisplacement inverse i)
    (general _) (general _) (disjoint i) (counts i).1 live
  rw [address, mask, (counts i).2] at lo hi
  refine ⟨?_, fun r temp outside => regs r temp (outside _) (outside _), mem, pc, status⟩
  funext lane
  unfold transposeWords WordSwap.transform swapWords
  by_cases first : lane = swap.left
  · subst lane
    rw [if_pos rfl]
    exact lo
  · rw [if_neg first]
    by_cases second : lane = swap.right
    · subst lane
      rw [if_pos rfl]
      exact hi
    · rw [if_neg second]
      exact regs _ (general lane) (fun same => first (injective _ _ same)) (fun same => second (injective _ _ same))

end Crypto.AES128CTR.X86_64
