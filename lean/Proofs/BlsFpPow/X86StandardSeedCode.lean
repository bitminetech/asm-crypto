import Proofs.BlsFpPow.X86StandardCapture
import Proofs.X25519Invert.X86Copy

namespace Crypto.BlsFpPow.X86_64.Standard

open X86
open Crypto.ChaCha20.X86_64 (relative)
open Crypto.X25519.Invert.X86_64 (copyPrefix)
open Crypto.Poly1305.X86_64 (leaWord)
open Crypto.BlsFpPow.X86_64 (movingCopy)

def onePointers (accelerated : Bool) (off size : Nat) : List Instr :=
  [⟨.lea .q .rcx (relative (BitVec.ofInt 64
      ((if accelerated then Crypto.BlsFpPow.Standard.x86ADXOneDelta else Crypto.BlsFpPow.Standard.x86OneDelta) - Int.ofNat (off + 7)))), 7⟩,
   leaWord .rdx .rsp (BitVec.ofNat 64 size) (if size = 0 then 4 else 5)]

def inputPointers : List Instr := [leaWord .rcx .rdi 0#64 3, leaWord .rdx .rsp 96#64 5]

def staticCopy : List Instr :=
  copyPrefix .rcx .rdx 0 0 (fun i => if i = 0 then 3 else 4) (fun i => if i = 0 then 3 else 4) 6

set_option maxRecDepth 18000 in
theorem seed_copy_sites (accelerated : Bool) :
    checkedFragment accelerated 23 (onePointers accelerated 23 48) = true ∧
    checkedFragment accelerated 35 staticCopy = true ∧
    checkedFragment accelerated 81 inputPointers = true ∧
    checkedFragment accelerated 89 (movingCopy 6) = true ∧
    checkedFragment accelerated 257 (onePointers accelerated 257 0) = true ∧
    checkedFragment accelerated 268 staticCopy = true := by
  cases accelerated <;> decide +kernel

end Crypto.BlsFpPow.X86_64.Standard
