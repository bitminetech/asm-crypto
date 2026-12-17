import Proofs.KzgComputeKzgProof.RISCVPair
import Proofs.KzgComputeKzgProof.RISCVDecodeEnv
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeKzgProof.RISCV64

variable {rom : Crypto.Baseline.Region → Prop}

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.RISCV64.SailPort
open Crypto.RISCV64 (Reg reg_put reg_advance)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (runCode run_append near_call_reg)

variable {base : Addr} {s u v : CPU} {size : Nat}
    {c : Invocation rom base s size}


structure DecodeRun (e : Decoding c u) (env : Environment rom base s size) (tick : Nat)
     {m : Machine} (board : ScalarBoard m) (state : StateAgrees m u) (es : Trace) (last : Machine) (v : CPU) : Prop where
  run : Crypto.Kzg.FrFromBytes.RISCV64.PointRun e.caller (e.context env tick board state) es (v,last)
  allowed : Allowed rom base s size es
  idle : Idle c v
  resume : Resume s u v
  pc : v.pc = u.reg 1#5
  keeps : ∀ p, (scope rom base s size).protected p → ¬(Crypto.Kzg.FrFromBytes.RISCV64.scope (decodeBase base) u).exclusive p → v.mem.cells p = u.mem.cells p
  agrees : StateAgrees last v
  system : SystemRegistersAgree m last

theorem decode_adapt (e : Decoding c u) (env : Environment rom base s size) (tick : Nat) {m : Machine} (board : ScalarBoard m) (state : StateAgrees m u)
    {es : Trace}  {last : Machine}
    (run : Crypto.Kzg.FrFromBytes.RISCV64.PointRun e.caller (e.context env tick board state) es (v,last)) :
    DecodeRun e env tick board state es last v := by
  have result := run.result
  have path := run.path
  have rights := run.allowed
  have keep : ∀ p, (scope rom base s size).protected p → ¬(Crypto.Kzg.FrFromBytes.RISCV64.scope (decodeBase base) u).exclusive p → v.mem.cells p = u.mem.cells p := by
    intro p hit off
    apply Crypto.Kzg.ComputeCells.RISCV64.sail_keeps path.1 (fun op => ⟨.core (.core (.core op)),rfl,rfl⟩) (Crypto.Kzg.ComputeCells.RISCV64.nested_holds env.schedule tick e.route hit)
    exact fun i hi a ha w => off ((rights i hi a ha).2.1 p w)
  have idle : Idle c v := by
    have same (p : Address) (hit : (scope rom base s size).protected p) : v.mem.perm p = u.mem.perm p :=
      Crypto.Kzg.ComputeCells.RISCV64.sail_permissions path.1 (fun op => ⟨.core (.core (.core op)),rfl,rfl⟩) (Crypto.Kzg.ComputeCells.RISCV64.nested_holds env.schedule tick e.route hit)
    refine ⟨e.intact keep,?_,?_⟩
    · intro p hit
      exact Crypto.Kzg.ComputeCells.RISCV64.sail_readable path.1 (fun op => ⟨.core (.core (.core op)),rfl,rfl⟩) (Crypto.Kzg.ComputeCells.RISCV64.nested_holds env.schedule tick e.route hit) (e.call.read p hit)
    · intro p hit
      simpa only [Arm64.Memory.canWrite,Arm64.Memory.allPerm,same p (.inr hit)] using e.call.write p hit
  refine ⟨run,fun i hi a ha => e.route.widen (rights i hi a ha),idle,?_,result.pc,keep,path.2.1,path.2.2⟩
  exact ⟨result.sp.trans e.call.stack,result.fixed _ (by decide),result.fixed _ (by decide)⟩

#print axioms decode_adapt

end Crypto.Kzg.ComputeKzgProof.RISCV64
