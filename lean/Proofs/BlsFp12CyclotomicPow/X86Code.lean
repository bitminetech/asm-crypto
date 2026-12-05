import Models.BlsFp12CyclotomicPowImage
import Proofs.BlsFp12CyclotomicPow.X86Scan
import Proofs.X25519Invert.X86Program
import Proofs.X86_64.FieldReplay

set_option autoImplicit false
set_option maxRecDepth 18000

namespace Crypto.BlsFp12CyclotomicPow.X86_64

open X86

def decodeChunk (bytes : Array UInt8) : Option Instr :=
  if bytes = #[0x78, 0x2d] then some ⟨.jcc .s 45#64, 2⟩
  else if bytes = #[0x79, 0xd3] then some ⟨.jcc .ns (-45#64), 2⟩
  else match Crypto.KzgBitReversal.X86_64.decodeChunk bytes with
    | some instruction => some instruction
    | none => Crypto.X25519.Invert.X86_64.decodeChunk bytes

def decodeAt := Crypto.X86_64.FieldReplay.decodeAt decodeChunk x86Instructions

def callSquare : Instr := ⟨.call (.rel (BitVec.ofInt 64 (x86SquareDelta - x86SquareOffset - 5))), 5⟩
def callMultiply : Instr := ⟨.call (.rel (BitVec.ofInt 64 (x86MultiplyDelta - x86MultiplyOffset - 5))), 5⟩

def decrement : Instr := ⟨.bin .sub .q (.reg .r13) (.imm 1#64), 4⟩
def shiftExponent : Instr := ⟨.shift .shr .q (.reg .rax) .cl, 3⟩
def lowBit : Instr := ⟨.bin .test .b (.reg .rax) (.imm 1#64), 2⟩

theorem linked_sites :
    decodeAt 0x1a = some ⟨.jcc .ne 0x21b#64, 6⟩ ∧
    decodeAt 0x632 = some scanTop ∧
    decodeAt 0x636 = some decrement ∧
    decodeAt 0x63a = some ⟨.jcc .s 45#64, 2⟩ ∧
    decodeAt x86SquareOffset = some callSquare ∧
    decodeAt 0x64d = some shiftExponent ∧
    decodeAt 0x650 = some lowBit ∧
    decodeAt 0x652 = some ⟨.jcc .e 15#64, 2⟩ ∧
    decodeAt x86MultiplyOffset = some callMultiply ∧
    decodeAt 0x663 = some decrement ∧
    decodeAt 0x667 = some ⟨.jcc .ns (-45#64), 2⟩ := by
  decide +kernel

theorem wrapper_decodes : (x86Instructions.mapM decodeChunk).isSome = true := by
  decide +kernel


open Crypto.Poly1305.X86_64 (loadWord saveWord)
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.KzgBitReversal.X86_64 (saved move immediate)

def capture : List Instr := (saved.map fun (r, width) => ⟨.push .q (.reg r), width⟩) ++
  [immediate .sub .rsp 8#64, move .rbx .rdi, move .rbp .rsi, loadWord .r12 .rdx 0 3]

def positiveLoad : Instr := ⟨.lea .q .rcx {base := some .rbp}, 4⟩
def outAddress : Instr := ⟨.lea .q .rdx {base := some .rbx}, 3⟩

def copyWord : List Instr :=
  [loadWord .rax .rcx 0 3, saveWord .rdx 0 .rax 3,
    ⟨.lea .q .rcx {base := some .rcx, disp := 8#64}, 4⟩,
    ⟨.lea .q .rdx {base := some .rdx, disp := 8#64}, 4⟩]

def initPositive : List Instr := [positiveLoad, outAddress] ++ (List.replicate 72 copyWord).flatten

def copyOneWord (i : Nat) : List Instr :=
  let width := if i = 0 then 3 else 4
  [loadWord .rax .rcx (BitVec.ofNat 64 (8*i)) width, saveWord .rdx (BitVec.ofNat 64 (8*i)) .rax width]

def initZero : List Instr :=
  [⟨.lea .q .rcx {ripRel := true, disp := BitVec.ofInt 64 (x86OneDelta - x86OneOffset - 7)}, 7⟩,
    outAddress] ++ ((List.range 6).map copyOneWord).flatten ++
  [⟨.lea .q .rcx {base := some .rbx, disp := 48#64}, 4⟩, ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩] ++
  (List.replicate 66 [saveWord .rcx 0 .rax 3, ⟨.lea .q .rcx {base := some .rcx, disp := 8#64}, 4⟩]).flatten

def fragment (offset : Nat) (ops : List Instr) : Bool :=
  (Crypto.Keccak256.decodeSequence decodeChunk Instr.len (Crypto.Keccak256.byteLength x86Instructions)
    0 x86Instructions).elim false fun decoded =>
      let suffix := decoded.dropWhile fun pair => pair.1 < offset
      (suffix.head?.map Prod.fst == some offset) && ((suffix.take ops.length).map Prod.snd == ops)

theorem initializers :
    fragment 0 capture = true ∧ fragment 0x20 initZero = true ∧ fragment 0x23b initPositive = true := by
  decide +kernel

def dispatch : List Instr :=
  [Crypto.KzgBitReversal.X86_64.test .r12, ⟨.jcc .ne 0x21b#64, 6⟩]

def squareArgs : List Instr :=
  [⟨.lea .q .rdi {base := some .rbx}, 3⟩, ⟨.lea .q .rsi {base := some .rbx}, 3⟩]

def multiplyArgs : List Instr :=
  squareArgs ++ [⟨.lea .q .rdx {base := some .rbp}, 4⟩]

def testArgs : List Instr :=
  [move .rax .r12, ⟨.mov .d (.reg .rcx) (.reg .r13), 3⟩]

def release : List Instr :=
  [immediate .add .rsp 8#64] ++ (saved.reverse.map fun (reg, width) => ⟨.pop .q (.reg reg), width⟩) ++
  [⟨.ret, 1⟩]

theorem fragments :
    fragment 0x17 dispatch = true ∧ fragment 0x63c squareArgs = true ∧
    fragment 0x654 multiplyArgs = true ∧ fragment 0x647 testArgs = true ∧
    fragment 0x22c release = true ∧ fragment 0x669 release = true := by
  decide +kernel

end Crypto.BlsFp12CyclotomicPow.X86_64
