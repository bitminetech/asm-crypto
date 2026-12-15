import Proofs.BlsSkToPk.X86Capture
import Proofs.BlsG1Neg.X86CopyLoop
import Proofs.BlsG1Mul.X86OneCopy

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5500000

namespace Crypto.BlsSkToPk.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append leaWord lea_word_effect)
open Crypto.BlsG1Neg.X86_64 (copySequence copy_sequence)
open Crypto.BlsG1Mul.Standard.X86_64 (copyOne)

theorem gate_bytes : gate =
    [⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩,⟨.jcc .ne 289#64,6⟩] := by decide +kernel

theorem generator_setup_bytes : generatorSetup =
    [⟨.lea .q .r12 {ripRel := true, disp := 0x9965#64},7⟩,
     leaWord .rcx .r12 0 4, leaWord .rdx .rsp 32 5] := by decide +kernel

theorem one_setup_bytes : oneSetup =
    [⟨.lea .q .rcx {ripRel := true, disp := 0x96fd#64},7⟩, leaWord .rdx .rsp 128 8] := by decide +kernel

theorem copy_bytes : generatorCopy = copySequence 12 ∧ oneCopy = copyOne 6 := by decide +kernel

end Crypto.BlsSkToPk.X86_64
