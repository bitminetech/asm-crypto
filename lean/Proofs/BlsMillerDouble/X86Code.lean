import Proofs.BlsMillerDouble.X86Prepare
import Proofs.BlsG2Double.X86Code

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 14000000
namespace Crypto.BlsMillerDouble.X86_64

open X86
open Crypto.BlsMiller (Stage)
open Crypto.BlsG2Double.X86_64 (zeroTest)
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.Poly1305.X86_64 (loadWord saveWord)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.Keccak256 (instructionAt)

def operations (adx : Bool) (sites : List (Stage × Nat)) : List Instr :=
  sites.flatMap fun (s, site) => arguments s ++ [call adx s site]

def skip : Instr := ⟨.jcc .e 518#64, 6⟩

def copyWord : List Instr :=
  [loadWord .rax .rcx 0 3, saveWord .rdx 0 .rax 3,
   ⟨.lea .q .rcx (fromReg .rcx 8), 4⟩, ⟨.lea .q .rdx (fromReg .rdx 8), 4⟩]

def copyZ : List Instr :=
  [⟨.lea .q .rcx (fromReg .r13 672), 7⟩, ⟨.lea .q .rdx (fromReg .rbp 192), 7⟩] ++
  (List.replicate 12 copyWord).flatten

def release : List Instr :=
  ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ :: returnCode 776#64 7

def code (adx : Bool) := capture ++ operations adx firstSites ++ zeroTest ++ [skip] ++
  operations adx remainingSites ++ copyZ ++ release

theorem exact_code (adx : Bool) : (bytes adx).mapM decodeChunk = some (code adx) := by
  cases adx <;> decide +kernel

theorem skip_decoded (adx : Bool) : instructionAt (decoded adx) 439 = some skip := by
  cases adx <;> decide +kernel

#print axioms exact_code
#print axioms skip_decoded

end Crypto.BlsMillerDouble.X86_64
