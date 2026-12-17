import Proofs.KzgBlobToKzgCommitment.ARMBridge
import Proofs.KzgBlobToKzgCommitment.ARMBounded
import Proofs.KzgG1Lincomb.ARMEqual
import Proofs.KzgBlobToKzgCommitment.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.BlobToKzgCommitment.ARM64

variable {rom : Crypto.Baseline.Region → Prop}

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.ARM64.Imported (runDecoded CPUProjection)
open Crypto.Poly1305.ARM64 (run_append)

variable {base : Word} {s u v : State} {size : Nat}
    {c : Invocation rom base s size}


open EthLib.Cryptography.Kzg (TrustedSetup Blob)
open Crypto.BlsG1Double (readPoint)
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.BlsFp12Mul.ARM64 (view_scoped restore_linked_path view_reg view_mem)
open Crypto.BlsG1Mul.ARM64.Standard (scheduled_owned)
open Crypto.Kzg.ComputeCells.ARM64 (Holds linked_permissions linked_readable)

variable {st : TrustedSetup} {blob : Blob}
structure LinearReturn (c : Invocation rom base s size) (st : TrustedSetup) (blob : Blob) (u v : State) : Prop where
  idle : Idle c v
  resume : Resume s u v
  pc : v.pc = u.readReg64 .lr
  dest : v.readReg64 .x22 = u.readReg64 .x22
  point : v.readReg64 .x24 = u.readReg64 .x24
  valid : Crypto.BlsG1Neg.Valid (readPoint (G1Lincomb.ARM64.view v) (buffers s size).point.base)
  value : reference size st blob = (0,some ⟨Crypto.BlsG1Compress.reference
    (readPoint (G1Lincomb.ARM64.view v) (buffers s size).point.base)⟩)

structure LinearRun (c : Invocation rom base s size) (env : Environment rom base s size) (tick : Nat)
    (u : State) (es : Trace) (v : State) : Prop where
  path : LinkedSchedule (G1Lincomb.ARM64.programs (lincombBase base)) env tick u es v
  rights : Allowed rom base s size es

theorem realize_linear (env : Environment rom base s size) (tick : Nat)
    {es : Trace} {x : State} (h : BoundedEntry c st blob u)
    (before : Intact c u)
    (path : G1Lincomb.ARM64.LocalPath (nested (limited c u)) (limited c u) es x)
    (res : G1Lincomb.ARM64.Result (nested (limited c u)) x) :
    ∃ out, LinearRun c env tick u es out ∧ LinearReturn c st blob u out := by
  obtain ⟨_,valid,value⟩ := h.value res

  have walk := path.1
  change Crypto.ARM64.Linked.LinkedExecution (G1Lincomb.ARM64.programs u.pc) (limited c u) es x at walk
  rw [h.args.pc] at walk
  have grants := walk.borrowed_accesses (view_scoped (loan c) u.mem)
  have rights : Allowed rom base s size es :=
    fun e he => (loan_route h.call).widen (grants e he)
  obtain ⟨serial,p,eq,frame⟩ := restore_linked_path (scope := loan c) walk u rfl
  obtain ⟨out,run,proj,same⟩ := scheduled_owned p rights env tick u rfl (fun _ _ => rfl)
  have plat := path.2
  rw [eq] at plat
  have platform := Crypto.BlsG1Compress.ARM64.platform_of_view (loan c) plat
  obtain ⟨pc,stack,live,reg⟩ := project proj
  have fixed (p : Address) (hit : (scope rom base s size).protected p) : Holds env p :=
    fun i v => (env.cells i v trivial p hit).symm

  have intact : Intact c out := by
    constructor
    · intro p hit
      exact (same p (.inl hit)).symm.trans ((frame p (fun w =>
        c.mapping.apart p hit w.1)).trans (before.shared p hit))
    · intro p hit
      have localHit := saves_inside c p hit
      exact (same p (.inr (.inl (c.local_inside p localHit)))).symm.trans
        ((frame p (fun w => w.2 localHit)).trans (before.saved p hit))
  have idle : Idle c out := by
    refine ⟨intact,fun p hit => linked_readable run (fixed p hit) (h.call.read p hit),?_⟩
    intro p hit
    have perms := linked_permissions run (fixed p (.inr hit))
    simpa only [Arm64.Memory.canWrite,Arm64.Memory.allPerm,perms] using h.call.write p hit
  have point : readPoint out.mem (buffers s size).point.base =
      readPoint serial.mem (buffers s size).point.base :=
    G1Fft.same_point h.call.ready.point_valid rfl
      (fun p hit => (same p (.inr (.inr (.inl (h.call.ready.point_inside p hit))))).symm)
  rw [eq] at valid value res
  simp only [G1Lincomb.ARM64.view,view_mem,readPoint,Crypto.BlsFpNeg.ARM64.readWords,
    Crypto.BlsFp6Mul.RISCV64.restricted_read64] at valid value

  refine ⟨out,⟨run,rights⟩,⟨idle,⟨stack.trans (res.stack.trans h.call.stack),live.trans res.live,
    (congrArg State.tpidrEl0 proj).symm.trans platform.threadPointer,
    (congrArg State.vregs proj).symm.trans platform.vectors,
    (congrArg State.fpsr proj).symm.trans platform.fpsr,
    (reg _).trans (platform.regs 18#5 (by decide))⟩,?_,?_,?_,?_,?_⟩⟩
  · exact pc.trans (res.pc.trans (view_reg _ _ _))
  · exact (reg _).trans ((view_reg _ _ _).symm.trans ((res.saved 5).trans (view_reg _ _ _)))
  · exact (reg _).trans ((view_reg _ _ _).symm.trans ((res.saved 7).trans (view_reg _ _ _)))
  · change Crypto.BlsG1Neg.Valid (readPoint out.mem (buffers s size).point.base)
    rw [point]
    exact valid
  · change reference size st blob = (0,some ⟨Crypto.BlsG1Compress.reference
      (readPoint out.mem (buffers s size).point.base)⟩)
    rw [point]
    exact value

#print axioms realize_linear
end Crypto.Kzg.BlobToKzgCommitment.ARM64
