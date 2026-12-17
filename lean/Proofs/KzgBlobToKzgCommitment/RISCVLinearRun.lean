import Proofs.KzgBlobToKzgCommitment.RISCVBridge
import Proofs.KzgBlobToKzgCommitment.RISCVBounded
import Proofs.KzgG1Lincomb.RISCVEqual
import Proofs.KzgBlobToKzgCommitment.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.BlobToKzgCommitment.RISCV64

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


open EthLib.Cryptography.Kzg (TrustedSetup Blob)
open Crypto.BlsG1Double (readPoint)
open Crypto.RISCV64 (Access MemorySchedule BorrowAgreement)
open Crypto.RISCV64.Linked (Loaded Replay)
open Crypto.BlsG1Mul.Standard.RISCV64 (restore_replay)
open Crypto.BlsFp6Mul.RISCV64 (restricted_scope view_register view_mem)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.Kzg.ComputeCells.RISCV64 (Holds Readable)
open private read_after from Proofs.KzgComputeCells.RISCVReadable

structure Physical (c : Invocation rom base s size) (u : CPU) : Prop where
  code : Loaded (G1Lincomb.RISCV64.images u) u.mem
  place : ∀ r, ChunkCodePlacement ((G1Lincomb.RISCV64.images u).bytes r)
    ((G1Lincomb.RISCV64.images u).address r) u.mem
  held : ∀ p, G1Lincomb.RISCV64.codeBytes u p → (scope rom base s size).protected p

def Placement (c : Invocation rom base s size) :=
  ∀ u, SameImage rom base s u → u.pc = lincombBase base → Physical c u

section
variable {p : Addr} {es : Trace}
theorem linear_readable {entry : CPU} {P : Addr → Prop} {env : MemorySchedule P}
    {tick : Nat} {s out : CPU} {m n : Machine}
    (path : G1Lincomb.RISCV64.SailRun entry env tick m s es n out)
    (h : Holds env p) : Readable out.mem s.mem p := by
  induction path with
  | nil => exact fun ok => ok
  | @cons tick _ _ _ before _ op _ _ _ _ _ _ _ _ ih =>
    let actual := before.write (env.advance tick before)
    exact ih.trans ((read_after (.core op) actual p).trans (Readable.same (h tick before)))

theorem linear_permissions {entry : CPU} {P : Addr → Prop} {env : MemorySchedule P}
    {tick : Nat} {s out : CPU} {m n : Machine}
    (path : G1Lincomb.RISCV64.SailRun entry env tick m s es n out)
    (h : Holds env p) : out.mem.perm p = s.mem.perm p := by
  induction path with
  | nil => rfl
  | @cons tick _ _ _ before _ op _ _ _ _ _ _ _ _ ih =>
    let actual := before.write (env.advance tick before)
    exact ih.trans (((Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.Op.core op).permissions actual p).trans (by
      change (env.advance tick before).perm p = _
      simp only [Arm64.Memory.perm,h tick before]))

end

variable {st : TrustedSetup} {blob : Blob}
structure LinearReturn (c : Invocation rom base s size) (st : TrustedSetup) (blob : Blob) (u v : CPU) : Prop where
  idle : Idle c v
  resume : Resume s u v
  pc : v.pc = u.reg 1#5
  dest : v.reg 20#5 = u.reg 20#5
  point : v.reg 22#5 = u.reg 22#5
  valid : Crypto.BlsG1Neg.Valid (readPoint (G1Lincomb.RISCV64.view v) (buffers s size).point.base)
  value : reference size st blob = (0,some ⟨Crypto.BlsG1Compress.reference
    (readPoint (G1Lincomb.RISCV64.view v) (buffers s size).point.base)⟩)

structure LinearRun (c : Invocation rom base s size) (env : Environment rom base s size) (tick : Nat)
    (m : Machine) (u : CPU) (es : Trace) (last : Machine) (v : CPU) : Prop where
  path : G1Lincomb.RISCV64.SailRun u env.schedule tick m u es last v
  rights : Allowed rom base s size es
  state : StateAgrees last v
  system : SystemRegistersAgree m last

theorem realize_linear (env : Environment rom base s size) (tick : Nat)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m u)
    (place : Placement c)
    {es : Trace} {x : CPU} (h : BoundedEntry c st blob u)
    (before : Intact c u)
    (path : G1Lincomb.RISCV64.LocalPath (nested (limited c u)) (limited c u) es x)
    (res : G1Lincomb.RISCV64.Result (nested (limited c u)) x) :
    ∃ last out, LinearRun c env tick m u es last out ∧ LinearReturn c st blob u out := by
  obtain ⟨_,valid,value⟩ := h.value res

  have code := place u h.call.fixed h.args.pc
  have walk := G1Lincomb.RISCV64.Walk.linked (base := u) path
  have grants := walk.borrowed_accesses (restricted_scope (loan c) u.mem)
  have rights : Allowed rom base s size es :=
    fun e he a ha => (loan_route h.call).widen (grants e he a ha)
  obtain ⟨serial,p,eq,frame⟩ := restore_replay (scope := loan c) walk u rfl
  obtain ⟨out,scheduled,same⟩ := p.scheduled env.schedule tick (BorrowAgreement.refl _ _)
    (fun i hi a ha => within_scope (rights i hi a ha)) (fun i j hj => code.held _ ⟨i,j,by omega,rfl⟩)
  obtain ⟨last,run,state,sys⟩ := G1Lincomb.RISCV64.scheduled_transfer_preserves_system u scheduled
    code.code code.place code.held env.ram rights board view
  have reg (i) : out.reg i = serial.reg i := by rw [CPU.reg,← same.registers];rfl
  have platform (i) (hi : i = 3#5 ∨ i = 4#5) : out.reg i = u.reg i :=
    (reg i).trans (G1Lincomb.RISCV64.replay_platform u u serial p code.code i hi)
  have fixed (p : Address) (hit : (scope rom base s size).protected p) : Holds env.schedule p :=
    fun i v => (env.schedule.preserves i v p hit).symm

  have intact : Intact c out := by
    constructor
    · intro p hit
      exact (same.memory p (.inl hit)).symm.trans ((frame p (fun w =>
        c.mapping.apart p hit w.1)).trans (before.shared p hit))
    · intro p hit
      have localHit := saves_inside c p hit
      exact (same.memory p (.inr (.inl (c.local_inside p localHit)))).symm.trans
        ((frame p (fun w => w.2 localHit)).trans (before.saved p hit))
  have idle : Idle c out := by
    refine ⟨intact,fun p hit => linear_readable run (fixed p hit) (h.call.read p hit),?_⟩
    intro p hit
    have perms := linear_permissions run (fixed p (.inr hit))
    simpa only [Arm64.Memory.canWrite,Arm64.Memory.allPerm,perms] using h.call.write p hit
  have point : readPoint out.mem (buffers s size).point.base =
      readPoint serial.mem (buffers s size).point.base :=
    G1Fft.same_point h.call.ready.point_valid rfl
      (fun p hit => (same.memory p (.inr (.inr (.inl (h.call.ready.point_inside p hit))))).symm)
  rw [eq] at valid value res
  simp only [G1Lincomb.RISCV64.view,view_mem,readPoint,Crypto.BlsFpNeg.ARM64.readWords,
    Crypto.BlsFp6Mul.RISCV64.restricted_read64] at valid value

  refine ⟨last,out,⟨run,rights,state,sys⟩,⟨idle,⟨(reg _).trans (res.stack.trans h.call.stack),
    platform _ (.inl rfl),platform _ (.inr rfl)⟩,same.pc.symm.trans res.pc,
    (reg _).trans (res.saved 5),(reg _).trans (res.saved 7),?_,?_⟩⟩
  · change Crypto.BlsG1Neg.Valid (readPoint out.mem (buffers s size).point.base)
    rw [point]
    exact valid
  · change reference size st blob = (0,some ⟨Crypto.BlsG1Compress.reference
      (readPoint out.mem (buffers s size).point.base)⟩)
    rw [point]
    exact value

#print axioms realize_linear
end Crypto.Kzg.BlobToKzgCommitment.RISCV64
