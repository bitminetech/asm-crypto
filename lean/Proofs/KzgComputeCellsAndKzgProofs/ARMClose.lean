import Proofs.KzgComputeCellsAndKzgProofs.ARMResult
import Proofs.KzgComputeCellsAndKzgProofs.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64
open EthLib.Cryptography.Kzg (TrustedSetup)
variable {st otherSetup : TrustedSetup}

variable {rom : Crypto.Baseline.Region → Prop}
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Arm64 (State)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)

variable {base : Word} {s t u v : State} {size k off : Nat}
    {c : Invocation rom base s size} {env : Environment rom base s size} {fpcr : BitVec 32} {es : Trace}
    {d : Invocation rom base t size} {alt : Environment rom base t size} {fp : BitVec 32}

theorem Public.begin (same : Public s t size) (c : Invocation rom base s size) (d : Invocation rom base t size) :
    opening s = opening t := by
  have work : s.readReg64 .x2 = t.readReg64 .x2 := congrArg Buffers.work same.areas
  rw [opening,opening,enter_trace _ c.saves c.read_size,enter_trace _ d.saves d.read_size,
    c.pc,d.pc,same.stack,work,c.start.1,d.start.1]

theorem Public.exit (same : Public s t size)
    (p : Checked c env fpcr k es u) (q : Checked d alt fp k es v)
    (left : Restoring st c u off) (right : Restoring otherSetup d v off) :
    ∃ events x y, Done st c env fpcr (k + 16) events x ∧ Done otherSetup d alt fp (k + 16) events y := by
  obtain ⟨x,fx,runx⟩ :=
    left.intact.finish c left.resume env es.length left.site left.pc
  obtain ⟨y,fy,runy⟩ :=
    right.intact.finish d right.resume alt es.length right.site right.pc
  have eq : fx = fy := by rw [runx.trace,runy.trace,same.stack_eq,same.link]
  subst fy
  exact ⟨_,x,y,left.complete p runx,right.complete q runy⟩

#print axioms Public.exit

end Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64
