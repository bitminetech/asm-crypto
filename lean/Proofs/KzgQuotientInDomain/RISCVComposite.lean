import Proofs.KzgQuotientInDomain.RISCVCalls
import Proofs.KzgQuotientInDomain.RISCVLinked
import Proofs.KzgBatchInverse.RISCVComposite
import Proofs.KzgFrAdd.RISCVPath
import Proofs.KzgFrSub.RISCVPath

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain.RISCV64
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.Linked (Images Loaded Replay checkFragment fragment_replay)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (Op observations execute DataGrants)
set_option maxRecDepth 18000
set_option maxHeartbeats 14000000

def batch (base : Addr) := receiver base .batch

theorem mul_base (base : Addr) :
    BatchInverse.RISCV64.receiver (batch base) .forward = receiver base .mul := by
  unfold batch receiver BatchInverse.RISCV64.receiver
  rw [BitVec.add_assoc]
  rfl

inductive Piece where
  | main
  | child (r : BatchInverse.RISCV64.Piece)
  | add
  | sub

def images (base : Addr) : Images Piece where
  bytes
    | .main => Image.riscvInstructions
    | .child r => (BatchInverse.RISCV64.images (batch base)).bytes r
    | .add => FrAdd.riscvInstructions
    | .sub => FrSub.riscvInstructions
  address
    | .main => base
    | .child r => (BatchInverse.RISCV64.images (batch base)).address r
    | .add => receiver base .add
    | .sub => receiver base .sub
  decoder
    | .main => Crypto.P256.PointMul.RISCV64.decodeChunk
    | .child r => (BatchInverse.RISCV64.images (batch base)).decoder r
    | .add | .sub => fun bytes => (Crypto.AES128CTR.RISCV64.decodeChunk bytes).map Op.core

variable {base : Addr} {s t : CPU} {events : List (List Access)}

theorem embed_main {entry : CPU} (path : Replay (imagesAt entry) s events t) :
    Replay (images entry.pc) s events t := by
  induction path with
  | nil => exact .nil _
  | step fetched grants _ ih => exact Replay.step (images := images entry.pc) (r := Piece.main) fetched grants ih

theorem embed_batch (path : Replay (BatchInverse.RISCV64.images (batch base)) s events t) :
    Replay (images base) s events t := by
  induction path with
  | nil => exact .nil _
  | @step s t r op es fetched grants _ ih =>
    exact Replay.step (images := images base) (r := Piece.child r) (op := op) fetched grants ih

abbrev Core := Crypto.AES128CTR.RISCV64.Op

theorem extend (ops : List Core) (s : CPU)
    (grants : Crypto.AES128CTR.RISCV64.DataGrants ops s) :
    DataGrants (ops.map Op.core) s ∧
      execute (ops.map Op.core) s = Crypto.P256.ModAdd.RISCV64.execute ops s ∧
      observations (ops.map Op.core) s = Crypto.AES128CTR.RISCV64.observations ops s := by
  induction ops generalizing s with
  | nil => exact ⟨trivial,rfl,rfl⟩
  | cons op tail ih =>
    obtain ⟨g,e,h⟩ := ih (op.step s) grants.2
    exact ⟨⟨grants.1,g⟩,e,congrArg (List.cons (op.accesses s)) h⟩

theorem embed_core {r : Piece} {ops : List Core}
    (checked : checkFragment (images base) r 0 (ops.map Op.core) = true)
    (code : Loaded (images base) s.mem) (pc : s.pc = (images base).address r)
    (exec : CodeGrants ((images base).bytes r) ((images base).address r) s)
    (grants : Crypto.AES128CTR.RISCV64.DataGrants ops s) :
    Replay (images base) s (Crypto.AES128CTR.RISCV64.observations ops s)
      (Crypto.P256.ModAdd.RISCV64.execute ops s) := by
  obtain ⟨g,e,h⟩ := extend ops s grants
  rw [← e,← h]
  exact fragment_replay checked (by simpa using pc) code exec g

theorem add_checked (base : Addr) :
    checkFragment (images base) .add 0 (FrAdd.RISCV64.code.map Op.core) = true := by
  change checkFragment (images 0) .add 0 (FrAdd.RISCV64.code.map Op.core) = true
  decide +kernel

theorem sub_checked (base : Addr) :
    checkFragment (images base) .sub 0 (FrSub.RISCV64.code.map Op.core) = true := by
  change checkFragment (images 0) .sub 0 (FrSub.RISCV64.code.map Op.core) = true
  decide +kernel

end Crypto.Kzg.QuotientInDomain.RISCV64
