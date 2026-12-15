import Proofs.Secp256k1LiftX.RISCVParityPath
import Proofs.Secp256k1LiftX.Stages

namespace Crypto.Secp256k1.LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.RISCV64.Linked (Replay)
open Crypto.Poly1305.RISCV64 (Op dataEvents checkFragment)
open Crypto.P256.PointLoad.RISCV64 (observations_public)

def phaseCode : Phase → List Op
  | .root => compareOutput ++ [compareResult]
  | .init one => initCode one
  | .copy y => copyCode y
  | .parity => parityCode
  | .success => [successStatus]

def phaseOffset : Phase → Nat
  | .root => 520
  | .init one => initOffset one
  | .copy y => copyOffset y
  | .parity => 612
  | .success => 680

def phaseTrace (part : Phase) (u : CPU) := blockTrace (phaseCode part) u

structure PhaseAt (base : BitVec 64) (s : CPU) (part : Phase) (next : Nat) (u : CPU) : Prop where
  regs : Registers base s u
  pc : u.pc = base + BitVec.ofNat 64 (phaseOffset part)
  after : (execute (phaseCode part) u).pc = base + BitVec.ofNat 64 next

theorem PhaseAt.common {base : BitVec 64} {s t u v : CPU} {part next}
    (a : PhaseAt base s part next u) (b : PhaseAt base t part next v)
    (same : work s = work t) : SameSite u v :=
  ⟨a.pc.trans b.pc.symm,
    a.regs.stack.trans ((congrArg (fun d => d.locals.base) same).trans b.regs.stack.symm),
    a.regs.output.trans ((congrArg (fun d => d.point.base) same).trans b.regs.output.symm),
    a.regs.pool.trans b.regs.pool.symm⟩

private theorem checked (part : Phase) : checkFragment frameImage (phaseOffset part) (phaseCode part) = true := by
  cases part with
  | root => exact comparison_image.1
  | success => exact comparison_image.2
  | init b => cases b <;> decide +kernel
  | copy b => cases b <;> decide +kernel
  | parity => decide +kernel

private theorem phase_data {u v : CPU} (same : SameSite u v) (part : Phase) :
    dataEvents (phaseCode part) u = dataEvents (phaseCode part) v := by
  cases part with
  | root => rw [phaseCode,finish_observations u,finish_observations v,same.stack]
  | init b => rw [phaseCode,init_data b u,init_data b v,same.stack]
  | parity => rw [phaseCode,parity_data,parity_data,same.stack]
  | success => exact Eq.trans (show dataEvents (phaseCode .success) u = [] from rfl) rfl
  | copy y =>
    cases y
    · change dataEvents Crypto.P256.PointLoad.RISCV64.copyOne u = dataEvents Crypto.P256.PointLoad.RISCV64.copyOne v
      rw [Crypto.P256.PointLoad.RISCV64.copy_events u,Crypto.P256.PointLoad.RISCV64.copy_events v,
        same.pool,same.output]
    · change dataEvents Candidate.copyOne u = dataEvents Candidate.copyOne v
      rw [Candidate.copy_events u,Candidate.copy_events v,
        same.stack,same.output]

theorem PhaseAt.public_trace {base : BitVec 64} {s t u v : CPU} {part next}
    (a : PhaseAt base s part next u) (b : PhaseAt base t part next v)
    (same : work s = work t) : phaseTrace part u = phaseTrace part v := by
  have eq := a.common b same
  rw [phaseTrace,phaseTrace,observations_block,observations_block]
  exact observations_public (checked part) eq.pc (phase_data eq part)

end Crypto.Secp256k1.LiftX.RISCV64
