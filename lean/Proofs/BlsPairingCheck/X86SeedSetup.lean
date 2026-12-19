import Proofs.BlsPairingCheck.X86CaptureTrace

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.KzgBitReversal.X86_64 (move)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.X86_64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]
open Crypto.BlsMillerLoop.X86_64 (CanRead CanWrite)
open Crypto.BlsFp6Mul.X86_64 (Subset)

variable {start s t u : X86.Cpu} {auth : Authority} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : X86.Cpu} {rights : Authority}
open Crypto.BlsFp12CyclotomicPow.X86_64 (observations Grants)
open Crypto.KzgBitReversal.X86_64 (immediate)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observed)

variable {q : Probe} {j : Nat} {a : Word}
open Crypto.ARM64.Imported (caller_region_read)
open Crypto.BlsFp12CyclotomicPow.X86_64 (clear)
open Crypto.BlsMiller (Allows)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsMillerLoop (OneAccess)
open Crypto.ARM64.Imported (caller_region_write)
open Crypto.Poly1305.X86_64 (saveWord)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observed)
open Crypto.BlsFp12Mul (values)
open Crypto.BlsFp12CyclotomicPow (oneValue)

variable {xs : List Pair} {answer : Bool}
open Crypto.BlsPairingCheck.Image
open Crypto.BlsMillerLoop.X86_64 (SeedBlock)
open Crypto.BlsFp12CyclotomicPow.ARM64 (initializeOne)
open Crypto.BlsMillerLoop (CopyAccess)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsFp12Conjugate.X86_64 (src dst)
open Crypto.BlsFp12CyclotomicPow.X86_64 (copyOneWord zeroWord)
open Crypto.BlsMillerLoop.X86_64 (relative_one)

def seedDest (s : X86.Cpu) : Word := s.regs.get .rbp

def limbSetup : List Instr :=
  [⟨.lea .q .rcx {ripRel := true,disp := BitVec.ofInt 64 (x86OneDelta-40)},7⟩,
   ⟨.lea .q .rdx (fromReg .rbp 0),4⟩]
def clearSetup : List Instr := [⟨.lea .q .rcx (fromReg .rbp 48),4⟩,clear]

theorem seed_checked :
    scalarCheck 33 limbSetup = true ∧
    scalarCheck 44 ((List.range 6).map copyOneWord).flatten = true ∧
    scalarCheck 90 clearSetup = true ∧
    scalarCheck 96 (List.replicate 66 zeroWord).flatten = true := by
  cases ‹FeatureProfile› with | mk fast => cases fast <;> decide +kernel

omit [FeatureProfile] in
theorem prepare_limb (s : X86.Cpu) (live : s.ms = none) (base : Word) (pc : s.rip = base + BitVec.ofNat 64 33) :
    let t := execute limbSetup s
    SeedBlock s t 11#64 (memory s) ∧ src t = oneBase base ∧ dst t = seedDest s := by
  dsimp only
  all_goals refine ⟨⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩,?_,?_⟩
  all_goals simp (config := {decide := true}) [limbSetup,memory,BlsMillerLoop.X86_64.memory,seedDest,
      src,dst,execute,live,Crypto.BlsFp2Neg.X86_64.lea_reg,Regs.get_set_ne,relative_one,pc,oneBase,BitVec.add_assoc]

omit [FeatureProfile] in
theorem prepare_clear (s : X86.Cpu) (live : s.ms = none) :
    let t := execute clearSetup s
    SeedBlock s t 6#64 (memory s) ∧ t.regs.get .rcx = seedDest s + 48#64 ∧ t.regs.get .rax = 0#64 := by
  dsimp only
  all_goals refine ⟨⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩,?_,?_⟩
  all_goals simp (config := {decide := true}) [clearSetup,memory,BlsMillerLoop.X86_64.memory,seedDest,
      execute,clear,Crypto.BlsFp2Neg.X86_64.lea_reg,live,
      Crypto.HMACSHA256.X86_64.xor_accumulator,Cpu.undefBit,Regs.get_set_ne,BitVec.add_assoc]

#print axioms seed_checked
#print axioms prepare_limb
#print axioms prepare_clear

end Crypto.BlsPairingCheck.X86_64
