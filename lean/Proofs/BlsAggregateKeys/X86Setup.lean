import Proofs.BlsAggregateKeys.X86Entry
import Proofs.BlsG1Neg.X86CopyLoop
import Proofs.BlsG1Mul.X86OneCopy

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5500000

namespace Crypto.BlsAggregateKeys.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append leaWord lea_word_effect)
open Crypto.BlsG1Neg.X86_64 (copySequence copy_sequence)
open Crypto.BlsG1Mul.Standard.X86_64 (copyOne)

open Crypto.BlsG1Add.Standard.X86_64 (clearEax fillZ)

def firstKey : Instr := ⟨.bin .add .q (.reg .r12) (.reg .rbx),3⟩
def startX : List Instr :=
  [⟨.lea .q .rcx {ripRel := true, disp := 0x91b6#64},7⟩, leaWord .rdx .rsp 0 4]
def startY : List Instr :=
  [⟨.lea .q .rcx {ripRel := true, disp := 0x917d#64},7⟩, leaWord .rdx .rsp 48 5]
def startZ : List Instr := [leaWord .rcx .rsp 96 5,clearEax]
def initCode := startX ++ copyOne 6 ++ startY ++ copyOne 6 ++ startZ ++ fillZ 6

theorem setup_bytes : setup = firstKey :: initCode := by decide +kernel

end Crypto.BlsAggregateKeys.X86_64
