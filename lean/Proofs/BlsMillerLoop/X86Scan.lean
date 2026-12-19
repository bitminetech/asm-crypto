import Proofs.BlsMillerLoop.X86RowProduct
import Proofs.BlsMillerLoop.X86RoundSquare

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open X86
open Crypto.BlsFp12Conjugate.X86_64 (src dst)
open Crypto.ChaCha20.X86_64 (fromReg execute)
open Crypto.BlsFp12CyclotomicPow.X86_64 (clear)
open Crypto.BlsFp12CyclotomicPow.X86_64 (copyOneWord zeroWord observations Grants)
open Crypto.Baseline (Authority)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)

open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observed)
open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (read8_of_cell)
variable [FeatureProfile]
open EthLib.Cryptography.Bls (Fp12)
open Crypto.BlsFp6Mul.X86_64 (restrict)
variable {start : Cpu} {auth : Authority} {s t : X86.Cpu} {es : List Event} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}
variable {m n : Arm64.Memory} {site : Site} {v : BlsMillerLoop.State}
  {f : Fp12} {left right : List Row} {r : Row} {add : Bool}

structure Engine (start : Cpu) (auth : Authority) (b : Buffers) (k : Stack) (m : Arm64.Memory)
    (s : X86.Cpu) : Prop where
  active : Active start auth b k s
  calls : Calls start auth b k s
  point : PointData start auth b k m s
  fields : FieldData start auth b k m s
  args : Arguments b s

theorem Engine.after (e : Engine start auth b k m s) (a : Active start auth b k t)
    (path : Path start auth s es t) (regs : Fixed s t) (frame : PassFrame b k (memory s) (memory t)) :
    Engine start auth b k m t :=
  ⟨a,e.calls.after path,e.point.after path frame.fixed,e.fields.after path frame.fixed,e.args.keep regs⟩

def scanPC (add : Bool) (i n : Nat) :=
  if i < n then (rowSweep add).repeatAt else (rowSweep add).leaveAt

structure Scan (start : Cpu) (auth : Authority) (b : Buffers) (k : Stack) (m : Arm64.Memory)
    (add : Bool) (left right : List Row) (f : Fp12) (s : X86.Cpu) : Prop where
  engine : Engine start auth b k m s
  row : OnRow b left.length s
  pos : s.rip = start.rip + BitVec.ofNat 64 (scanPC add left.length b.count)
  value : Walk b (memory s) add left right f


theorem Scan.beginAt (a : Scan start auth b k m add left (r::right) f s) :
    s.rip = start.rip + BitVec.ofNat 64 (rowSweep add).repeatAt := by
  rw [a.pos,scanPC,if_pos a.value.position]

theorem Scan.next (a : Scan start auth b k m add left (r::right) f s)
    (path : Path start auth s es t) (u : Active start auth b k t) (regs : Carried s t)
    (impact : Impact b k (memory s) (memory t))
    (pos : t.rip = start.rip + BitVec.ofNat 64 (rowSweep add).bumpAt)
    (value : Walk b (memory t) add (left ++ [r]) right f) :
    let phase := rowSweep add
    let w := phase.advance t
    Path start auth s (es ++ phase.events t) w ∧
    Advanced phase start.rip b left.length t w ∧
    Scan start auth b k m add (left ++ [r]) right f w ∧ InPass s w ∧
    PassFrame b k (memory s) (memory w) := by
  have layout := u.layout
  have own : k.link ≤ k.own := by omega
  have onRow := a.row.keep regs impact a.engine.active.top (u.top.trans a.engine.active.top.symm) u.fits (by omega)
  obtain ⟨tail,step,active,effect,frame⟩ := u.bump _ a.value.position pos onRow
  have joined := path.append tail
  have kept := regs.pass.trans step.kept
  have fixed := impact.passFrame.trans frame
  have updated : Walk b (memory ((rowSweep add).advance t)) add (left ++ [r]) right f :=
    effect.holds u.fits own u.access.frame value
  refine ⟨joined,step,⟨a.engine.after active joined kept.fixed fixed,?_,?_,updated⟩,kept,fixed⟩
  · rw [List.length_append,List.length_singleton]
    exact step.onRow
  · rw [List.length_append,List.length_singleton]
    exact step.pc

#print axioms Engine.after
#print axioms Scan.beginAt
#print axioms Scan.next

end Crypto.BlsMillerLoop.X86_64
