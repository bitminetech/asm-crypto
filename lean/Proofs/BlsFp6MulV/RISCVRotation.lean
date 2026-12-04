import Proofs.BlsFp6MulV.RISCVPrepare
import Proofs.BlsFp6MulV.RISCVCopy
import Proofs.BlsFp6MulV.Memory

namespace Crypto.BlsFp6MulV.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.AES128CTR.RISCV64 (Op runDecoded)
open Crypto.Poly1305.RISCV64 (scalar)
open Crypto.BlsFp12Conjugate.RISCV64 (source target)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords)

inductive Phase where
  | high | middle | low

def Phase.setup : Phase → List Op
  | .high => highArgs
  | .middle => middleArgs
  | .low => lowArgs

def Phase.source (kind : Phase) (s : CPU) : Addr :=
  match kind with
  | .high => s.reg 18#5 + 96#64
  | .middle => s.reg 18#5
  | .low => s.reg 2#5

def Phase.target (kind : Phase) (s : CPU) : Addr :=
  match kind with
  | .high => s.reg 9#5 + 192#64
  | .middle => s.reg 9#5 + 96#64
  | .low => s.reg 9#5

def Phase.bytes : Phase → Nat
  | .high => 10
  | .middle => 8
  | .low => 6

def Phase.run (kind : Phase) (s : CPU) := runCopy (runDecoded kind.setup s) 12

structure Phase.Routed (kind : Phase) (s t : CPU) : Prop where
  source : BlsFp12Conjugate.RISCV64.source t = kind.source s
  target : BlsFp12Conjugate.RISCV64.target t = kind.target s
  count : t.reg 7#5 = 12#64
  savedDst : t.reg 9#5 = s.reg 9#5
  savedSrc : t.reg 18#5 = s.reg 18#5
  stack : t.reg 2#5 = s.reg 2#5
  memory : t.mem = s.mem
  cursor : t.pc = s.pc + BitVec.ofNat 64 kind.bytes

theorem setup_effect (kind : Phase) (s : CPU) : kind.Routed s (runDecoded kind.setup s) := by
  cases kind <;> constructor <;>
    simp (config := {decide := true}) [Phase.setup, highArgs, middleArgs, lowArgs, runDecoded, scalar, Op.step,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, BlsFp12Conjugate.RISCV64.source, BlsFp12Conjugate.RISCV64.target, Phase.source,
      Phase.target, Phase.bytes, Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance,
      BitVec.add_assoc]

structure Phase.Effect (kind : Phase) (s t : CPU) : Prop where
  memory : t.mem = copyWords s.mem (kind.target s) (kind.source s) 12
  savedDst : t.reg 9#5 = s.reg 9#5
  savedSrc : t.reg 18#5 = s.reg 18#5
  stack : t.reg 2#5 = s.reg 2#5
  pc : t.pc = s.pc + BitVec.ofNat 64 (kind.bytes + 18)

theorem phase_effect (kind : Phase) (s : CPU)
    (dst : (copiedRegion (kind.target s) 12).Valid) (src : (copiedRegion (kind.source s) 12).Valid)
    (apart : (copiedRegion (kind.target s) 12).Disjoint (copiedRegion (kind.source s) 12)) :
    kind.Effect s (kind.run s) := by
  let pre := runDecoded kind.setup s
  have setup : kind.Routed s pre := setup_effect kind s
  have run := copy_prefix_effect pre setup.count (by rw [setup.target]; exact dst)
    (by rw [setup.source]; exact src) (.inr (by rw [setup.target, setup.source]; exact apart)) 12 (by decide)
  unfold Phase.run
  refine ⟨?_, run.dstSaved.trans setup.savedDst, run.srcSaved.trans setup.savedSrc, run.stack.trans setup.stack, ?_⟩
  · rw [run.memory, setup.memory, setup.target, setup.source]
  · rw [run.pc, if_pos rfl, setup.cursor, BitVec.add_assoc, BitVec.ofNat_add]

end Crypto.BlsFp6MulV.RISCV64
