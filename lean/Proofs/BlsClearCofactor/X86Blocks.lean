import Proofs.BlsClearCofactor.X86Linked
import Proofs.BlsClearCofactor.Layout
import Proofs.Poly1305.X86CallerFrame
import Proofs.HMACSHA256.X86Return

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 7500000

namespace Crypto.BlsClearCofactor.X86_64
open Crypto.BlsClearCofactorImage
open Crypto.P256.PointMul.X86_64 (decodeChunk)
open X86
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
open Crypto.Poly1305.X86_64 (callerEnter)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.ChaCha20.X86_64 (fromReg)
variable [FeatureProfile]

def move (dst src : GPR) : Instr := ⟨.mov .q (.reg dst) (.reg src),3⟩
def capture : List Instr := callerEnter 8#64 4
def savePointers := [move .rbx .rdx,move .rbp .rdi,move .r12 .rsi]
def start := capture ++ savePointers
def clear : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩
def finish := clear :: returnCode 8#64 4

def addrReg : Slot → GPR
  | .input => .rbp
  | .result => .rbx
  | _ => .r12

def arg (r : GPR) (i : Slot) : Instr :=
  ⟨.lea .q r (fromReg (addrReg i) (BitVec.ofNat 64 i.offset)),
    if i == .result then 3 else if i.offset == 0 then 4 else 8⟩

def setup : Crypto.BlsClearCofactor.Op → List Instr
  | .signed a b d | .add a b d => [arg .rdi a,arg .rsi b,arg .rdx d]
  | .psi a d | .neg a d | .double a d => [arg .rdi a,arg .rsi d]
  | .psi2 a => [arg .rdi a]

def delta : Callee → Int
  | .signed => x86SignedDelta
  | .psi => x86PsiDelta
  | .double => x86DoubleDelta
  | .psi2 => x86Psi2Delta
  | .neg => if hasADX then x86ADXNegDelta else x86NegDelta
  | .add => x86AddDelta

def callOffset (n : Site) := x86Calls[n.val]'n.isLt
def startOffset (n : Nat) := if n = 0 then 23 else (x86Calls[n-1]?.getD 0) + 5

def jump (n : Site) : Instr :=
  ⟨.call (.rel (BitVec.ofInt 64 (delta (op n).callee - callOffset n - 5))),5⟩
def block (n : Site) := setup (op n) ++ [jump n]
def body := (List.finRange 12).flatMap block
theorem partition : instructions.mapM decodeChunk = some (start ++ body ++ finish) := by
  rename_i profile
  obtain ⟨flag⟩ := profile
  cases flag <;> decide +kernel

#print axioms partition
end Crypto.BlsClearCofactor.X86_64
