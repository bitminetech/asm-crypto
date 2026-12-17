import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVDigestSafety
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVValidationRun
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

namespace DigestArgs

theorem checked (ctx : IndexMark.Context base b stk fixed s)
    (h : Working s b q q.m) (pc : Located base .hashArgs s) :
    ctx.Checked (trace base (s.reg 2#5) b q) (Block.hashArgs.eval s) := by
  have obs := observed h
  unfold Located at pc
  rw [pc] at obs
  rw [trace,← obs]
  exact ctx.block pc (data ctx h) (by rw [obs];exact safe ctx h.ready _)

def before (base sp : Address) (b : Buffers) (q : Request) :=
  record (trace base sp b q) ++ record (CallSite.hash.events base sp)

theorem before_bound (base sp : Address) (b : Buffers) (q : Request) :
    (before base sp b q).length ≤ 18 := by
  change 18 ≤ 18
  decide

structure Sent (r : Runtime base b q fixed) (entries : Array CellChallenge.Entry) (tick : Nat)
    (x y : Point) (v : CPU) : Prop where
  path : Route r tick x (before base r.top b q) y
  pending : DigestArgs base b q entries v
  incoming : Available r y
  launch : Launch r.start v y.cpu .hash base
  held : HeldFrame r.start b x.cpu y.cpu

theorem send (a : Active r x) (h : Working x.cpu b q q.m)
    (tr : Transcript b q entries) (pc : Located base .hashArgs x.cpu)
    (tick : Nat) :
    ∃ y v, Sent r entries tick x y v := by
  have proof := checked a.context h pc
  obtain ⟨args,level,frame⟩ := serial r.entry h tr pc
  obtain ⟨z,path,ok,same⟩ := a.execute tick proof level
  rw [a.level] at path
  have pending := same.digestArgs args
  obtain ⟨y,v,call,avail,c,launch⟩ :=
    ok.dispatch (tick + (record (trace base r.top b q)).length) pending.pc
  exact ⟨y,v,.join (.items (.wrap path)) (.items (.wrap call)),
    c.digestArgs pending,avail,launch,
    ((frame.trans (same.held r.entry)).trans (c.held r.entry)).trans
      (launch.held r.entry)⟩

#print axioms checked
#print axioms send
end DigestArgs
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
