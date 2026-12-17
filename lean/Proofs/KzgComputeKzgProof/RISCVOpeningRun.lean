import Proofs.KzgComputeKzgProof.RISCVOpeningScheduled
import Proofs.KzgComputeKzgProof.RISCVBridge

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
namespace Crypto.Kzg.ComputeKzgProof.RISCV64
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
open EthLib.Cryptography.Kzg (TrustedSetup)
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort

variable {rom : Region → Prop} {base : Addr} {s u v : CPU} {size : Nat} {c : Invocation rom base s size}

variable {st : TrustedSetup}

structure OpeningRun (e : Opening c st u) (env : Environment rom base s size) (tick : Nat) {m : Machine} (board : ScalarBoard m) (state : StateAgrees m u) (es : Trace) (last : Machine) (v : CPU) : Prop where
  path : Crypto.Kzg.ProofImpl.RISCV64.PointScheduled (e.caller env board state) (e.context env tick board state) es v last
  result : Crypto.Kzg.ProofImpl.RISCV64.Outcome (e.caller env board state) v
  allowed : Allowed rom base s size es
  idle : Idle c v
  resume : Resume s u v
  pc : v.pc = u.reg 1#5
  outputs : OutputSame c u → OutputSame c v
  value : Computed (buffers s size) st (source s) (inputZ s) v.mem
  agrees : StateAgrees last v
  system : SystemRegistersAgree m last

theorem opening_adapt (e : Opening c st u) (env : Environment rom base s size) (tick : Nat) {m : Machine} (board : ScalarBoard m) (state : StateAgrees m u) (es : Trace) (last : Machine) (v : CPU)
    (path : Crypto.Kzg.ProofImpl.RISCV64.PointScheduled (e.caller env board state) (e.context env tick board state) es v last) (result : Crypto.Kzg.ProofImpl.RISCV64.Outcome (e.caller env board state) v)
    (access : Crypto.Kzg.ProofImpl.RISCV64.Allowed ((e.caller env board state).platform.session (e.context env tick board state)) es)
    (active : Crypto.Kzg.ProofImpl.RISCV64.ActiveBytes (openingContext c u) v) :
    OpeningRun e env tick board state es last v := by
  have keep (p : Address) (hp : (scope rom base s size).protected p)
      (off : ¬openingOwned u p) : v.mem.cells p = u.mem.cells p :=
    result.frame p (opening_covers c u p hp) off
  have intact : Intact c v := by
    constructor
    · intro p hit
      exact (keep p (.inl hit) (fun w => c.mapping.apart p hit (e.route.exclusive p w))).trans
        (e.before.shared p hit)
    · intro p hit
      have inside := saves_inside c p hit
      have stk := c.local_inside p inside
      refine (keep p (.inr (.inl stk)) ?_).trans (e.before.saved p hit)
      rintro (stack|work)
      · exact opening_separate e.call p ⟨stack,inside⟩
      · rw [opening_request e.args] at work
        exact c.mapping.stackStorage p ⟨stk,e.call.ready.opening_writes p work⟩
  have idle : Idle c v := by
    refine ⟨intact,?_,?_⟩
    · intro p hit
      by_cases own : openingOwned u p
      · exact (active p own).1
      · exact Crypto.Kzg.ComputeCells.RISCV64.Readable.same (keep p hit own) (e.call.read p hit)
    · intro p hit
      by_cases own : openingOwned u p
      · exact (active p own).2
      · simpa only [Arm64.Memory.canWrite,Arm64.Memory.allPerm,Arm64.Memory.perm,keep p (.inr hit) own]
          using e.call.write p hit
  have updates : OutputSame c u → OutputSame c v := by
    intro old p hit
    have held : (scope rom base s size).protected p := .inr (.inr (.inr hit))
    refine (keep p held ?_).trans (old p hit)
    rintro (stack|work)
    · have st := opening_inside e.call p stack
      exact hit.elim (fun out => c.mapping.stackOutput p ⟨st,out⟩)
        (fun ans => c.mapping.stackAnswer p ⟨st,ans⟩)
    · rw [opening_request e.args] at work
      have wr := e.call.ready.opening_writes p work
      exact hit.elim (fun out => e.call.ready.outputScratch p ⟨out,wr⟩)
        (fun ans => e.call.ready.answerScratch p ⟨ans,wr⟩)
  have value : (Crypto.Kzg.ProofImpl.RISCV64.request u).Result st u.mem v.mem := result.output
  rw [opening_request e.args] at value
  have succeeded := computed e.call.ready e.parsed e.scalar value
  refine ⟨path,result,fun i hi a ha => e.route.widen (access i hi a ha),idle,?_,result.pc,updates,succeeded,path.2.1,path.2.2⟩
  exact ⟨result.stack.trans e.call.stack,result.gp,result.tp⟩

#print axioms opening_adapt

end Crypto.Kzg.ComputeKzgProof.RISCV64
