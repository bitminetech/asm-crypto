import Proofs.BlsFp12CyclotomicPow.RISCVRetire
import Proofs.RISCV64.Generated.SailBlsFp12CyclotomicPowDecode

set_option autoImplicit false
set_option maxRecDepth 13000

namespace Crypto.BlsFp12CyclotomicPow.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.RISCV64.SailPort

def scalar (op : Crypto.RISCV64.Op) (width : Nat) : Op :=
  .core (Crypto.Poly1305.RISCV64.scalar op width)

def copyCycle : List Op :=
  [scalar (.load .double 28 29 0) 4, scalar (.store .double 28 30 0) 4,
    scalar (.addi 29 29 8) 2, scalar (.addi 30 30 8) 2, scalar (.addi 7 7 (-1#64)) 2,
    scalar (.branch .ne 7 0 (-14#64)) 4]

def zeroCycle : List Op :=
  [scalar (.store .double 0 30 0) 4, scalar (.addi 30 30 8) 2, scalar (.addi 7 7 (-1#64)) 2,
    scalar (.branch .ne 7 0 (-8#64)) 4]

def fragment (offset : Nat) (ops : List Op) : Bool :=
  decoded.elim false fun all =>
    let suffix := all.dropWhile fun pair => pair.1 < offset
    (suffix.head?.map Prod.fst == some offset) && decide (((suffix.take ops.length).map Prod.snd) = ops)

theorem seed_sites :
    fragment 0x34 copyCycle = true ∧ fragment 0x64 copyCycle = true ∧
    fragment 0xb4 copyCycle = true ∧ fragment 0x4e zeroCycle = true := by
  decide +kernel

theorem decoded_official (machine : RegisterMachine) (profile : DecodeProfile machine)
    (idx : Nat) (fits : idx < riscvInstructions.length) :
    ChunkImageDecodeAt sailInstruction decodeChunk riscvInstructions machine idx := by
  apply blsfp12cyclotomicpowDecodeAtStarts machine profile idx
  rw [← Option.some.inj blsfp12cyclotomicpowDecodeStartsComplete]
  exact List.mem_range.mpr fits

end Crypto.BlsFp12CyclotomicPow.RISCV64
