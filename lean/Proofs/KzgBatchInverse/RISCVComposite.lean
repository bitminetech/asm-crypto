import Proofs.KzgBatchInverse.RISCVInversePair
import Proofs.KzgBatchInverse.RISCVFragments

namespace Crypto.Kzg.BatchInverse.RISCV64
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.Linked (Images Loaded Replay)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (Op observations)
open Crypto.Kzg.FrPow.RISCV64
open Crypto.Kzg.FrInverse.Qualified (riscvPrefix)
open Crypto.Kzg.FrInverse.Qualified.RISCV64 (powerBase moveResult highAddress lowAddress tailJump prefixEvents)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

inductive Piece where
  | main
  | inverse
  | child (r : Routine)

def images (base : Addr) : Images Piece where
  bytes
    | .main => Image.riscvInstructions
    | .inverse => riscvPrefix
    | .child r => r.bytes
  address
    | .main => base
    | .inverse => receiver base .invert
    | .child r => r.address (powerBase (receiver base .invert))
  decoder
    | .main => Crypto.P256.PointMul.RISCV64.decodeChunk
    | _ => Crypto.Kzg.FrPow.RISCV64.decodeChunk

variable {base : Addr} {s t : CPU} {events : List (List Access)}

theorem embed_main {entry : CPU} (path : Replay (imagesAt entry) s events t) :
    Replay (images entry.pc) s events t := by
  induction path with
  | nil => exact .nil _
  | step fetched grants _ ih => exact Replay.step (images := images entry.pc) (r := Piece.main) fetched grants ih

theorem embed_power
    (path : LinkedReplay (powerBase (receiver base .invert)) s events t) :
    Replay (images base) s events t := by
  induction path with
  | nil => exact .nil _
  | @step s t r op es fetched grants _ ih =>
    exact Replay.step (images := images base) (r := Piece.child r) (op := op) fetched grants ih

theorem embed_multiply {ops : List Crypto.Poly1305.RISCV64.Op} (code : Loaded (images base) s.mem)
    (path : Crypto.Poly1305.RISCV64.Replay Routine.multiply.bytes (receiver base .forward) s ops events t) :
    Replay (images base) s events t := by
  rw [← Inversion.mul_base] at path
  exact embed_power (of_multiply ⟨fun r => code.bytes (.child r), fun r => code.readOnly (.child r)⟩ path)

private def inverseOps : List Op := [moveResult, highAddress, lowAddress, tailJump]

private theorem prefix_ok (base : Addr) : Crypto.RISCV64.Linked.checkFragment (images base) .inverse 0 inverseOps = true := by
  change Crypto.RISCV64.Linked.checkFragment (images 0) .inverse 0 inverseOps = true
  decide +kernel

private theorem prefix_trace (s : CPU) : observations inverseOps s = prefixEvents s.pc := by
  change [[Access.fetch s.pc 2], [Access.fetch (s.pc + 2#64) 4], [Access.fetch (s.pc + 2#64 + 4#64) 4],
    [Access.fetch (s.pc + 2#64 + 4#64 + 4#64) 2]] = _
  simp only [BitVec.add_assoc]
  rfl

theorem embed_inverse (c : Inversion.Call (receiver base .invert))
    (code : Loaded (images base) c.cpu.mem) (exec : CodeGrants riscvPrefix (receiver base .invert) c.cpu) :
    Replay (images base) c.cpu (Inversion.trace c) (Inversion.result c) := by
  have run := Crypto.RISCV64.Linked.fragment_replay (prefix_ok base) (s := c.cpu) (by simpa using c.pc) code exec (by exact ⟨rfl,rfl,rfl,rfl,trivial⟩)
  rw [prefix_trace,c.pc] at run
  have head : Replay (images base) c.cpu (prefixEvents (receiver base .invert)) c.child.cpu := by
    rw [c.childCPU]
    exact run
  exact head.append (embed_power c.child.serial_result.1)

end Crypto.Kzg.BatchInverse.RISCV64
