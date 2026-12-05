import Proofs.BlsFpFromBytes64.RISCVCode
import Proofs.KzgFrFromDigest.Encoding
import Proofs.AES128GHASH.RISCV64.LoadFrame

namespace Crypto.BlsFpFromBytes64.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (Op execute execute_append)
open Crypto.X25519.Add.RISCV64 (scalar)
open Crypto.Kzg.FrFromDigest (decodeWord scalar_load_word)
open AES128GHASH.RV64 (LoadRegs loadBE read_be_effect)

abbrev Lift := Crypto.AES128CTR.RISCV64.Op.core

def sourceOffset (index : Nat) : Nat := 56 - 8 * index

def readLimb (index : Nat) : List Op :=
  let off := sourceOffset index
  scalar (.load .byte 5 18 (BitVec.ofNat 64 off)) 4 ::
    (List.range 7).flatMap fun i =>
      [scalar (.slli 5 5 8) 2, scalar (.load .byte 6 18 (BitVec.ofNat 64 (off + i + 1))) 4,
        scalar (.or 5 5 6) 4]

def storeLimb (index : Nat) : Op := scalar (.store .double 5 2 (BitVec.ofNat 64 (8 * index))) 2

theorem load_limb_shape (index : Nat) : loadLimb index = readLimb index ++ [storeLimb index] := rfl

theorem lift_run (ops : List Op) (s : CPU) :
    AES128GHASH.RV64.runDecoded (ops.map Lift) s = execute ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih =>
    change AES128GHASH.RV64.runDecoded (tail.map Lift) (i.step s) = execute tail (i.step s)
    exact ih _

structure Decoded (i : Nat) (s t : CPU) : Prop where
  word : t.reg 5 = decodeWord s.mem (s.reg 18 + BitVec.ofNat 64 (sourceOffset i))
  source : t.reg 18 = s.reg 18
  memory : t.mem = s.mem
  pc : t.pc = s.pc + 74#64

set_option maxRecDepth 15000 in
theorem read_limb_effect (s : CPU) (i : Fin 8) : Decoded i s (execute (readLimb i) s) := by
  let off := BitVec.ofNat 64 (sourceOffset i)
  have regs : LoadRegs 5 18 6 := by constructor <;> decide +kernel
  have result := read_be_effect s 5 18 6 off regs 7
  have shape : AES128GHASH.RV64.loadStart 5 18 off ++ AES128GHASH.RV64.loadSuffix 5 18 6 off 7 =
      (readLimb i).map Lift := by
    fin_cases i <;> decide +kernel
  rw [shape, lift_run] at result
  rcases result with ⟨word, ptr, mem, pc⟩
  exact ⟨word.trans (scalar_load_word _ _), ptr, mem, pc⟩

end Crypto.BlsFpFromBytes64.RISCV64
