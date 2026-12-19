import Proofs.BlsMillerLoop.ARMRowProduct
import Proofs.BlsMillerLoop.ARMRoundSquare

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)
open Arm64 (Instr)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.BlsFp12CyclotomicPow.ARM64 (pairCopy zeroPair)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (decodeAt)
open Crypto.ARM64.Imported (instructionObservation)
open Arm64 (ConditionHolds)
open Crypto.ARM64.Imported (InstructionObservation allPerm_true_iff)
open EthLib.Cryptography.Bls (Fp12)
variable {base : Word} {s t : Arm64.State} {es : List InstructionObservation} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}
variable {m n : Arm64.Memory} {site : Site} {v : BlsMillerLoop.State}
  {f : Fp12} {left right : List Row} {r : Row} {add : Bool}

structure Engine (base : Word) (b : Buffers) (k : Stack) (m : Arm64.Memory)
    (s : Arm64.State) : Prop where
  active : Active base b k s
  calls : Calls base b k s
  point : PointData base b k m s
  fields : FieldData base b k m s
  args : Arguments b s

theorem Engine.after (e : Engine base b k m s) (a : Active base b k t)
    (path : Path base s es t) (regs : Fixed s t) (frame : PassFrame b k (memory s) (memory t)) :
    Engine base b k m t :=
  ⟨a,e.calls.after path,e.point.after path frame.fixed,e.fields.after path frame.fixed,e.args.keep regs⟩

def scanPC (add : Bool) (i n : Nat) :=
  if i < n then (rowSweep add).repeatAt else (rowSweep add).leaveAt

structure Scan (base : Word) (b : Buffers) (k : Stack) (m : Arm64.Memory)
    (add : Bool) (left right : List Row) (f : Fp12) (s : Arm64.State) : Prop where
  engine : Engine base b k m s
  row : OnRow b left.length s
  pos : s.pc = base + BitVec.ofNat 64 (scanPC add left.length b.count)
  value : Walk b (memory s) add left right f


theorem Scan.beginAt (a : Scan base b k m add left (r::right) f s) :
    s.pc = base + BitVec.ofNat 64 (rowSweep add).repeatAt := by
  rw [a.pos,scanPC,if_pos a.value.position]

theorem Scan.next (a : Scan base b k m add left (r::right) f s)
    (path : Path base s es t) (u : Active base b k t) (regs : Carried s t)
    (impact : Impact b k (memory s) (memory t))
    (pos : t.pc = base + BitVec.ofNat 64 (rowSweep add).bumpAt)
    (value : Walk b (memory t) add (left ++ [r]) right f) :
    let phase := rowSweep add
    let w := phase.advance t
    Path base s (es ++ phase.events t) w ∧
    Advanced phase base b left.length t w ∧
    Scan base b k m add (left ++ [r]) right f w ∧ InPass s w ∧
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
  refine ⟨joined,step,⟨a.engine.after active joined kept.fixed fixed,?_,?_,updated⟩,kept,fixed⟩
  · rw [List.length_append,List.length_singleton]
    exact step.onRow
  · rw [List.length_append,List.length_singleton]
    exact step.pc

#print axioms Engine.after
#print axioms Scan.beginAt
#print axioms Scan.next

end Crypto.BlsMillerLoop.ARM64
