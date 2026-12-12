import Models.KzgValidateG1Image
import Proofs.BlsKeyValidate.X86Image
import Proofs.BlsG1Uncompress.X86InfinityZero
import Proofs.BlsG1Uncompress.X86StoreOne
import Proofs.P256PointLoad.Decode

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace Crypto.KzgValidateG1.X86_64

open X86
open Crypto.KzgValidateG1.Image
open Crypto.Keccak256 (decodeSequence instructionAt)
open Crypto.X86_64.Linked (Family sumFamily)
open Crypto.Poly1305.X86_64 (callerEnter move leaWord)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.BlsG1Uncompress.X86_64 (tailScan zeroCode)
open Crypto.BlsFp12CyclotomicPow.X86_64 (copyOneWord)

def bytes (adx : Bool) := if adx then x86ADXInstructions else x86Instructions

def decodeChunk (raw : Array UInt8) : Option Instr :=
  (BlsKeyValidate.X86_64.decodeChunk raw).orElse
    fun _ => (Crypto.P256.PointLoad.X86_64.decodeChunk raw).filter (fun i => i.len = raw.size)

def wrapperInstruction (adx : Bool) (offset : Nat) : Option Instr :=
  instructionAt (decodeSequence decodeChunk Instr.len 283 0 (bytes adx)) offset

def wrapperFlow (adx : Bool) (offset : Nat) := do
  let i ← wrapperInstruction adx offset
  let flow ← Crypto.AES128CTR.X86_64.flow offset i
  pure (i.len, flow)

def capture : List Instr := callerEnter 8#64 4 ++ [move .rbx .rdi, move .rbp .rsi]

def headerCompare : Instr := ⟨.bin .cmp .b (.mem (fromReg .rbx 0)) (.imm (-64#64)), 3⟩

def headerBranch : Instr := ⟨.jcc .ne 0xe4, 6⟩

def tailTest : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩

def tailBranch : Instr := ⟨.jcc .ne 0xb6, 6⟩

def pointArgs : List Instr := [move .rdi .rbx, move .rsi .rbp]

def pointCall : Instr := ⟨.call (.rel (BitVec.ofInt 64 (x86PointDelta - 268))), 5⟩

def copyOne (offset : Nat) (d : Val) : List Instr :=
  [⟨.lea .q .rcx {ripRel := true, disp := BitVec.ofInt 64 (x86OneDelta - Int.ofNat offset - 7)}, 7⟩,
   leaWord .rdx .rbp d 4] ++ (List.range 6 |>.map copyOneWord).flatten

def infinity : List Instr :=
  copyOne 75 0 ++ copyOne 132 48 ++ zeroCode ++ [⟨.mov .d (.reg .rax) (.imm 0), 5⟩]

def finish : List Instr := returnCode 8#64 4

def checked (adx : Bool) (offset : Nat) : List Instr → Bool
  | [] => true
  | i :: rest => decide (Crypto.X86_64.FieldReplay.decodeAt decodeChunk (bytes adx) offset = some i) && checked adx (offset + i.len) rest

theorem wrapper_layout (adx : Bool) :
    BlsG1Decode.checkedLayout (wrapperFlow adx) 283 [(263, x86PointDelta)] [256,282] = true := by
  cases adx <;> decide +kernel

theorem fragments (adx : Bool) :
    checked adx 0 capture = true ∧
    checked adx 20 [headerCompare, headerBranch] = true ∧
    checked adx 29 tailScan = true ∧
    checked adx 66 [tailTest, tailBranch] = true ∧
    checked adx 75 infinity = true ∧
    checked adx 242 finish = true ∧
    checked adx 257 pointArgs = true ∧
    checked adx 263 [pointCall] = true ∧
    checked adx 268 finish = true := by
  cases adx <;> repeat' apply And.intro <;> decide +kernel

def pointBase (base : Val) : Val := base + BitVec.ofInt 64 x86PointDelta

def wrapperFamily (adx : Bool) (base : Val) : Family Unit :=
  { BlsG1Uncompress.X86_64.wrapperFamily base with
    bytes := fun _ => bytes adx
    decoder := fun _ => decodeChunk }

abbrev ImageKind (adx : Bool) := Unit ⊕ BlsKeyValidatePoint.X86_64.LinkedImage adx

def family (adx : Bool) (base : Val) : Family (ImageKind adx) :=
  sumFamily (wrapperFamily adx base) (BlsKeyValidatePoint.X86_64.family adx (pointBase base))

end Crypto.KzgValidateG1.X86_64
