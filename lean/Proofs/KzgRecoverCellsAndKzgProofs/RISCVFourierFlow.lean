import Proofs.KzgRecoverCellsAndKzgProofs.RISCVPointFlow

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Native
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Entrance
open EthLib.Cryptography.Kzg (CosetEvals)
open Crypto.Baseline (Address Region)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.Kzg.VerifyImpl.RISCV64.Stages (Log)
open Crypto.RISCV64.SailPort
open Crypto.BlsClearCofactor.RISCV64 (Ambient)
variable {ctx : Context} {child : Extension ctx} {s t u w z : CPU} {l : Layout} {v : Input}
  {ys : List CosetEvals} {xs log tr es fs : Transform.Log}

open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeRights)
open Crypto.BlsG2Uncompress.RISCV64 (Stable)

section
open Crypto.Kzg.Fft.RISCV64 (images Piece codeBytes SailRun replay_platform scheduled_transfer_preserves_system)

theorem fftStable {pc : Address} (path : Crypto.Kzg.Fft.RISCV64.Linked.Replay (images pc) s log t) :
    Stable s t := by
  refine ⟨funext path.keeps_permissions,?_,?_⟩
  · intro p n ok
    induction path with
    | nil => exact ok
    | @step s t r op es _ _ _ ih =>
      apply ih
      exact op.readable s p n ok
  · intro p fixed
    induction path with
    | nil => rfl
    | @step s t r op es _ grants _ ih =>
      exact (ih (by rw [op.permissions];exact fixed)).trans (op.protected_cell s p grants fixed)

inductive FftCall (ctx : Context) (env : Ambient ctx.parent) :
    Nat → Machine → CPU → Log → Machine → CPU → Prop where
  | run {pc} {i m x e n y} (path : SailRun pc env.schedule i m x e n y) :
      FftCall ctx env i m x (nativeEvents e) n y

theorem fft {b} {j : Spectral.Plain b ctx.place s}
    (accept : Contains child (FftCall ctx)) (g : Rights ctx s)
    (h : Spectral.Pass j xs log t) : Serial ctx child s (xs ++ log) t := by
  have first := wrap (child := child) g h.setup
  rw [← j.machine] at first
  have path := h.execution.path
  have fixed := replay_platform _ _ _ path j.callee.code
  refine join first ⟨⟨fixed 3 (.inl rfl),fixed 4 (.inr rfl)⟩,first.next.advance (fftStable path),?_⟩
  intro env tick m x live
  let base := j.callee.cpu.pc
  have rights := path.borrowed_accesses first.next.perm.permissions
  have held : ∀ p, codeBytes j.callee.cpu p → ctx.parent.protected p := by
    rintro _ ⟨r,i,hi,rfl⟩
    exact first.next.perm.permissions.exec _
      ((Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp (j.callee.place r).executable i hi)
  have cells (i : Piece) (j' : Nat) (hj : j' < byteLength ((images base).bytes i) + 2) :=
    live.agree.memory _ (held _ ⟨i,j',hj,rfl⟩)
  have code : Crypto.Kzg.Fft.RISCV64.Linked.Loaded (images base) x.mem := by
    refine ⟨?_,?_⟩
    · intro i j' hj
      exact (congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _ (cells i j' (by omega)).symm)).trans
        (j.callee.code.bytes i j' hj)
    · intro i j' hj
      have same := cells i j' (by omega)
      change j.callee.cpu.mem.cells ((images base).address i + BitVec.ofNat 64 j') =
        x.mem.cells ((images base).address i + BitVec.ofNat 64 j') at same
      simpa only [Arm64.Memory.perm, ← same] using j.callee.code.readOnly i j' hj
  have place (i : Piece) : ChunkCodePlacement ((images base).bytes i) ((images base).address i) x.mem :=
    ⟨(j.callee.place i).window,(Crypto.ARM64.Imported.canExec_cells_eq _ _ _ _ (cells i)).symm.trans
      (j.callee.place i).executable,(j.callee.place i).packed⟩
  obtain ⟨y,scheduled,agree⟩ := path.scheduled env.schedule tick live.agree
    (fun i hi a ha => within_scope (rights i hi a ha))
    (fun i j' hj => held _ ⟨i,j',by omega,rfl⟩)
  obtain ⟨k,sail,state,sys⟩ := scheduled_transfer_preserves_system j.callee.cpu scheduled code place held
    env.ram rights live.board live.state
  exact ⟨k,y,.call (accept env (.run sail)),⟨live.board.of_system sys,state,agree⟩,sys,nativeRights rights⟩
end

section
open Crypto.Kzg.BatchInverse.RISCV64 (images Piece codeBytes SailRun replay_platform scheduled_transfer_preserves_system)

theorem invertStable {pc : Address} (path : Crypto.RISCV64.Linked.Replay (images pc) s log t) :
    Stable s t := by
  refine ⟨funext path.keeps_permissions,?_,?_⟩
  · intro p n ok
    induction path with
    | nil => exact ok
    | @step s t r op es _ _ _ ih =>
      apply ih
      cases op
      · exact Crypto.AES128CTR.RISCV64.Op.keeps_read _ s p n ok
      · exact ok
  · intro p fixed
    induction path with
    | nil => rfl
    | @step s t r op es _ grants _ ih =>
      exact (ih (by rw [op.permissions];exact fixed)).trans (op.protected_cell s p grants fixed)

inductive BatchInverseCall (ctx : Context) (env : Ambient ctx.parent) :
    Nat → Machine → CPU → Log → Machine → CPU → Prop where
  | run {i m x e n y} (path : SailRun env.schedule i m x e n y) :
      BatchInverseCall ctx env i m x (nativeEvents e) n y

theorem invert {j : Inverting.Invoke ctx.place s}
    (accept : Contains child (BatchInverseCall ctx)) (g : Rights ctx s)
    (h : Inverting.Pass j xs log t) : Serial ctx child s (xs ++ log) t := by
  have first := wrap (child := child) g h.setup
  rw [← j.machine] at first
  have path := h.execution.path
  have fixed := replay_platform _ _ _ path j.callee.code
  refine join first ⟨⟨fixed 3 (.inl rfl),fixed 4 (.inr rfl)⟩,first.next.advance (invertStable path),?_⟩
  intro env tick m x live
  let base := j.callee.cpu.pc
  have rights := path.borrowed_accesses first.next.perm.permissions
  have held : ∀ p, codeBytes j.callee.cpu p → ctx.parent.protected p := by
    rintro _ ⟨r,i,hi,rfl⟩
    exact first.next.perm.permissions.exec _
      ((Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp (j.callee.place r).executable i hi)
  have cells (i : Piece) (j' : Nat) (hj : j' < byteLength ((images base).bytes i) + 2) :=
    live.agree.memory _ (held _ ⟨i,j',hj,rfl⟩)
  have code : Crypto.RISCV64.Linked.Loaded (images base) x.mem := by
    refine ⟨?_,?_⟩
    · intro i j' hj
      exact (congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _ (cells i j' (by omega)).symm)).trans
        (j.callee.code.bytes i j' hj)
    · intro i j' hj
      have same := cells i j' (by omega)
      change j.callee.cpu.mem.cells ((images base).address i + BitVec.ofNat 64 j') =
        x.mem.cells ((images base).address i + BitVec.ofNat 64 j') at same
      simpa only [Arm64.Memory.perm, ← same] using j.callee.code.readOnly i j' hj
  have place (i : Piece) : ChunkCodePlacement ((images base).bytes i) ((images base).address i) x.mem :=
    ⟨(j.callee.place i).window,(Crypto.ARM64.Imported.canExec_cells_eq _ _ _ _ (cells i)).symm.trans
      (j.callee.place i).executable,(j.callee.place i).packed⟩
  obtain ⟨y,scheduled,agree⟩ := path.scheduled env.schedule tick live.agree
    (fun i hi a ha => within_scope (rights i hi a ha))
    (fun i j' hj => held _ ⟨i,j',by omega,rfl⟩)
  obtain ⟨k,sail,state,sys⟩ := scheduled_transfer_preserves_system j.callee.cpu scheduled code place held
    env.ram rights live.board live.state
  exact ⟨k,y,.call (accept env (.run sail)),⟨live.board.of_system sys,state,agree⟩,sys,nativeRights rights⟩
end

#print axioms fftStable
#print axioms fft
#print axioms invertStable
#print axioms invert
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Native
