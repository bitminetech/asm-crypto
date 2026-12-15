import Proofs.Secp256k1LiftX.X86ParityPath
import Proofs.Secp256k1LiftX.Stages

namespace Crypto.Secp256k1.LiftX.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (dataEvents)

def phaseCode : Phase → List Instr
  | .root => compareOutput ++ [compareResult]
  | .init one => initCode one
  | .copy y => copyCode y
  | .parity => parityCode
  | .success => [successStatus]

def phaseOffset : Phase → Nat
  | .root => 271
  | .init one => initOffset one
  | .copy y => copyOffset y
  | .parity => 441
  | .success => 558

def phaseTrace (part : Phase) (u : Cpu) := parentTrace (phaseCode part) u

structure PhaseAt (base : BitVec 64) (s : Cpu) (part : Phase) (next : Nat) (u : Cpu) : Prop where
  regs : Registers base s u
  pc : u.rip = base + BitVec.ofNat 64 (phaseOffset part)
  after : (execute (phaseCode part) u).rip = base + BitVec.ofNat 64 next
  live : (execute (phaseCode part) u).ms = none

theorem PhaseAt.common {base : BitVec 64} {s t u v : Cpu} {part next}
    (a : PhaseAt base s part next u) (b : PhaseAt base t part next v)
    (same : work s = work t) : SameSite u v :=
  ⟨a.pc.trans b.pc.symm,
    a.regs.stack.trans ((congrArg (fun d => d.locals.base) same).trans b.regs.stack.symm),
    a.regs.output.trans ((congrArg (fun d => d.point.base) same).trans b.regs.output.symm),
    a.regs.pool.trans b.regs.pool.symm,a.regs.live,b.regs.live⟩

private theorem checked (part : Phase) : checkPath (phaseOffset part) (phaseCode part) = true := by
  cases part with
  | root => exact comparison_image.1
  | success => exact comparison_image.2
  | init b => cases b <;> decide +kernel
  | copy b => cases b <;> decide +kernel
  | parity => decide +kernel

private theorem phase_data {u v : Cpu} (same : SameSite u v) (part : Phase) :
    dataEvents (phaseCode part) u = dataEvents (phaseCode part) v := by
  cases part with
  | root => rw [phaseCode,finish_observations u same.liveA,finish_observations v same.liveB,same.stack]
  | init b => rw [phaseCode,init_data b u same.liveA,init_data b v same.liveB,same.stack]
  | parity => rw [phaseCode,parity_data,parity_data,same.stack]
  | success => exact Eq.trans (show dataEvents (phaseCode .success) u = some [] from rfl) rfl
  | copy y =>
    cases y
    · change dataEvents Crypto.P256.PointLoad.X86_64.copyOne u = dataEvents Crypto.P256.PointLoad.X86_64.copyOne v
      rw [Crypto.P256.PointLoad.X86_64.copy_events u same.liveA,Crypto.P256.PointLoad.X86_64.copy_events v same.liveB,
        same.pool,same.output]
    · change dataEvents Candidate.copyOne u = dataEvents Candidate.copyOne v
      rw [Candidate.copy_events u same.liveA,Candidate.copy_events v same.liveB,
        same.stack,same.output]

theorem PhaseAt.public_trace {base : BitVec 64} {s t u v : Cpu} {part next}
    (a : PhaseAt base s part next u) (b : PhaseAt base t part next v)
    (same : work s = work t) : phaseTrace part u = phaseTrace part v := by
  have eq := a.common b same
  exact parent_public (checked part) eq.pc a.live b.live (phase_data eq part)

end Crypto.Secp256k1.LiftX.X86_64
