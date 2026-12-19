import Proofs.BlsMillerLoop.RISCVRowProduct
import Proofs.BlsMillerLoop.RISCVRoundSquare

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open Crypto.RISCV64 (CPU Instruction)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (execute scalar scalar_step Op)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (copyCycle zeroCycle loop loopObservations observations DataGrants)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.RISCV64 (Branch reg_zero)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64 (Addr)
open EthLib.Cryptography.Bls (Fp12)
variable {start : CPU} {s t : Crypto.RISCV64.CPU} {es : Trace} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}
variable {m n : Arm64.Memory} {site : Site} {v : BlsMillerLoop.State}
  {f : Fp12} {left right : List Row} {r : Row} {add : Bool}

structure Engine (start : CPU) (b : Buffers) (k : Stack) (m : Arm64.Memory)
    (s : Crypto.RISCV64.CPU) : Prop where
  active : Active start b k s
  calls : Calls start b k s
  point : PointData start b k m s
  fields : FieldData start b k m s
  args : Arguments b s

theorem Engine.after (e : Engine start b k m s) (a : Active start b k t)
    (path : Path start s es t) (regs : Fixed s t) (frame : PassFrame b k (memory s) (memory t)) :
    Engine start b k m t :=
  ⟨a,e.calls.after path,e.point.after path frame.fixed,e.fields.after path frame.fixed,e.args.keep regs⟩

def scanPC (add : Bool) (i n : Nat) :=
  if i < n then (rowSweep add).repeatAt else (rowSweep add).leaveAt

structure Scan (start : CPU) (b : Buffers) (k : Stack) (m : Arm64.Memory)
    (add : Bool) (left right : List Row) (f : Fp12) (s : Crypto.RISCV64.CPU) : Prop where
  engine : Engine start b k m s
  row : OnRow b left.length s
  pos : s.pc = start.pc + BitVec.ofNat 64 (scanPC add left.length b.count)
  value : Walk b (memory s) add left right f
  mode : Mode add s

theorem Scan.beginAt (a : Scan start b k m add left (r::right) f s) :
    s.pc = start.pc + BitVec.ofNat 64 (rowSweep add).repeatAt := by
  rw [a.pos,scanPC,if_pos a.value.position]

theorem Scan.next (a : Scan start b k m add left (r::right) f s)
    (path : Path start s es t) (u : Active start b k t) (regs : Carried s t)
    (impact : Impact b k (memory s) (memory t))
    (pos : t.pc = start.pc + BitVec.ofNat 64 (rowSweep add).bumpAt)
    (value : Walk b (memory t) add (left ++ [r]) right f) :
    let phase := rowSweep add
    let w := phase.advance t
    Path start s (es ++ phase.events t) w ∧
    Advanced phase start.pc b left.length t w ∧
    Scan start b k m add (left ++ [r]) right f w ∧ InPass s w ∧
    PassFrame b k (memory s) (memory w) := by
  have layout := u.layout
  have own : k.link ≤ k.own := by omega
  have onRow := a.row.keep regs
  obtain ⟨tail,step,active,effect,frame⟩ := u.bump _ a.value.position pos onRow
  have joined := path.append tail
  have kept := regs.pass.trans step.kept
  have fixed := impact.passFrame.trans frame
  have updated : Walk b (memory ((rowSweep add).advance t)) add (left ++ [r]) right f :=
    effect.holds u.fits own u.access.frame value
  refine ⟨joined,step,⟨a.engine.after active joined kept.fixed fixed,?_,?_,updated,?_⟩,kept,fixed⟩
  · rw [List.length_append,List.length_singleton]
    exact step.onRow
  · rw [List.length_append,List.length_singleton]
    exact step.pc
  · exact kept.s25.trans a.mode

#print axioms Engine.after
#print axioms Scan.beginAt
#print axioms Scan.next

end Crypto.BlsMillerLoop.RISCV64
