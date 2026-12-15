import Proofs.Secp256k1PointMul.X86Replay
import Proofs.P256PointAdd.X86Copy
import Proofs.Poly1305.X86CallerFrame

namespace Crypto.Secp256k1.PointMul.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.PointAdd.X86_64 (CopyLayout copies)

set_option maxRecDepth 18000
set_option maxHeartbeats 7000000

def saveCode : List Instr := Crypto.Poly1305.X86_64.callerEnter 296#64 7
def clearStatus : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩

def restoreCode : List Instr := clearStatus :: Crypto.HMACSHA256.X86_64.returnCode 296#64 7

def enterPointers : List Instr :=
  [Crypto.P256.PointLoad.X86_64.moveArgument .rbx .rdx,
    Crypto.P256.PointLoad.X86_64.moveArgument .rbp .rsi,
    ⟨.lea .q .r15 {ripRel := true, disp := 0x10ea#64}, 7⟩]

def copyInputLayout : CopyLayout :=
  ⟨.rdi, .rsp, 0, 192, (fun i => if i = 0 then 3 else 4), fun _ => 8, by decide, by decide⟩

def copyOneLayout : CopyLayout :=
  ⟨.r15, .rsp, 40, 32, (fun _ => 4), fun _ => 5, by decide, by decide⟩

def copyOutputLayout : CopyLayout :=
  ⟨.rsp, .rbx, 0, 0, (fun i => if i = 0 then 4 else 5), fun i => if i = 0 then 3 else 4,
    by decide, by decide⟩

def copyInput : List Instr := copies copyInputLayout 12
def copyOne : List Instr := copies copyOneLayout 4
def copyOutput : List Instr := copies copyOutputLayout 12

def zeroCoordinate (off : Nat) : List Instr :=
  (List.range 4).map fun i =>
    ⟨.mov .q (.mem {base := some .rsp, disp := BitVec.ofNat 64 (off + 8 * i)}) (.imm 0),
      if off = 0 ∧ i = 0 then 8 else 9⟩

def seedIndex : List Instr := [⟨.mov .d (.reg .r12) (.imm 255), 6⟩]

theorem native_entry_exit :
    enter = saveCode ++ enterPointers ++ copyInput ++ zeroCoordinate 0 ++ copyOne ++ zeroCoordinate 64 ++ seedIndex ∧
    leave.take (copyOutput.length + restoreCode.length) = copyOutput ++ restoreCode := by
  decide +kernel

theorem boundary_checked :
    checkFragment 0 saveCode = true ∧ checkFragment 17 enterPointers = true ∧
    checkFragment 30 copyInput = true ∧ checkFragment 173 (zeroCoordinate 0) = true ∧
    checkFragment 208 copyOne = true ∧ checkFragment 244 (zeroCoordinate 64) = true ∧
    checkFragment 280 seedIndex = true ∧ checkFragment 378 copyOutput = true ∧
    checkFragment 484 restoreCode = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end Crypto.Secp256k1.PointMul.X86_64
