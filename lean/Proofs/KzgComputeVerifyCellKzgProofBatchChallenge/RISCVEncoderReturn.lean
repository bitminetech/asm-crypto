import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVEncoderCall
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

open Crypto.Baseline (Address Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64.Linked (Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.RISCV64 (MemorySchedule)
open Crypto.RISCV64.SailPort

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (AccessEvent EnvironmentAccess)
open Crypto.KzgValidateG1.RISCV64 (Event)

variable {base : Address} {s u v w : CPU} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {r d : Runtime base b q fixed} {tick : Nat} {es : Trace}

open Crypto.Reference.KzgCellIndices (check)
variable {x y z t : Point}

open Iteration (Record record)
variable {f g : Record} {n m ta tb : Nat}

variable {entries : Array CellChallenge.Entry}

open Crypto.Kzg.FrToBytes.RISCV64
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)
open Crypto.Kzg.ComputeCells.RISCV64 (Holds sail_readable sail_permissions)

namespace EncoderArgs.Sent

variable {a : Sent r entries tick x y v} {m : EncoderImage r}
    {k : Nat} (h : a.Run m k es z)
include h

theorem carried : Carried b (stack r.start) fixed y.cpu z.cpu := by
  constructor
  · intro p shared
    apply h.kept p (.inl shared)
    exact fun own => r.entry.regions.apart p shared ((a.admitted m).delegate.exclusive p own)
  · intro rights
    have held (p : Address) (hit : (ownership b (stack r.start) fixed).protected p) : Holds r.env p :=
      fun i u => (r.env.preserves i u p hit).symm
    refine ⟨fun p hit => sail_readable h.path (fun op => ⟨.core (.core (.core op)),rfl,rfl⟩) (held p hit) (rights.read p hit),?_⟩
    intro p hit
    have same := sail_permissions h.path (fun op => ⟨.core (.core (.core op)),rfl,rfl⟩) (held p (.inr hit))
    simpa only [Arm64.Memory.canWrite,Arm64.Memory.allPerm,same] using rights.write p hit

theorem saved : Same x.cpu.mem z.cpu.mem (spill r.start) := by
  apply a.held.spills.trans
  intro p hit
  have inside := r.entry.spill_inside p hit
  apply h.kept p (.inr (.inl inside))
  rintro (out|st)
  · change (outputRegion y.cpu).Contains p at out
    rw [(a.admitted m).dest_area] at out
    exact r.entry.regions.stackOutput p ⟨inside,out⟩
  · exact a.launch.frame.separate 368 (by decide) p ⟨st,hit⟩

theorem active : Active r z := by
  exact ⟨⟨a.incoming.carried.trans (carried h),a.incoming.board.of_system h.system,h.state⟩,
    h.result.stack.trans a.launch.frame.level⟩

theorem platform : z.cpu.reg 3#5 = x.cpu.reg 3#5 ∧ z.cpu.reg 4#5 = x.cpu.reg 4#5 := by
  exact ⟨(h.result.fixed _ (by decide)).trans a.held.platform.1,
    (h.result.fixed _ (by decide)).trans a.held.platform.2⟩

theorem success : Located base (.leave .success) z.cpu ∧ statusWord z.cpu = 0 :=
  ⟨h.result.pc.trans a.launch.link,h.result.returnStatus⟩

#print axioms saved
#print axioms active
#print axioms platform
#print axioms success
end EncoderArgs.Sent
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
