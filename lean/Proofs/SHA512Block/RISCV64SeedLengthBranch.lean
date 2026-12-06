import Proofs.SHA512Block.RISCV64BorrowedSHA
import Proofs.SHA512Block.RISCV64SeedSignedBranch
import Proofs.SHA512Block.RISCV64SeedLengthStore

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open LeanRV64D LeanRV64D.Functions

def lengthBranchParcel := Crypto.SHA512SeedImage.RISCV64.final[54]!

theorem lengthBranchParcel_exact : lengthBranchParcel = #[0xe3, 0xd6, 0x03, 0xfe] := by decide +kernel

private def lengthBranchByte (j : Nat) := lengthBranchParcel[j]!.toBitVec

private def lengthBranchImage : List (Array UInt8) := [lengthBranchParcel]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem lengthBranchCertificate (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk lengthBranchImage s 0 := by
  sail_decode32 (0xfe03d6e3#32) in s under profile as aesInstruction
    agrees (Crypto.AES128CTR.RISCV64.decodeChunk lengthBranchParcel)

private theorem lengthBranchProjected (bytes : Nat) (ast : instruction)
    (checked : aesInstruction (bytes, ast) = some
      (Crypto.AES128CTR.RISCV64.Op.branchNonnegative 7#5 (-20#64))) :
    ast = .BTYPE (-20#13, .Regidx 0, .Regidx 7, .BGE) := by
  unfold aesInstruction at checked
  split at checked
  · simp at checked
  · simp at checked
  · simp at checked
  next off reg equation =>
    have same := Option.some.inj checked
    have parts := Crypto.AES128CTR.RISCV64.Op.branchNonnegative.inj same
    have offset : off = -20#13 := by
      have cropped := congrArg (fun w : Addr => w.setWidth 13) parts.2
      have identity (v : BitVec 13) : (v.signExtend 64).setWidth 13 = v := by
        apply (BitVec.eq_of_getLsbD_eq_iff).mpr
        intro i fit
        rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
        simp [fit, show i < 64 by omega]
      dsimp only at cropped
      rw [identity] at cropped
      exact cropped
    simp only at equation
    rw [equation]
    cases reg
    simp only [index] at parts
    rw [offset, parts.1]
    rfl
  next => cases picked : polyInstruction (bytes, ast) <;> simp [picked] at checked

private theorem lengthBranchAST (s : RegisterMachine) (profile : DecodeProfile s) :
    decodeResult s lengthBranchByte 0 lengthBranchParcel.size =
       some (4, .ok (.BTYPE ((-20#13), .Regidx 0, .Regidx 7, .BGE)) s) := by
  obtain ⟨bytes, ast, op, decoded, projected, legacy⟩ := lengthBranchCertificate s profile
  have fixed : Crypto.AES128CTR.RISCV64.decodeChunk lengthBranchImage[0]! =
      some (.branchNonnegative 7#5 (-20#64)) := by decide +kernel
  rw [fixed] at legacy
  have same := Option.some.inj legacy
  subst op
  rw [lengthBranchProjected bytes ast projected] at decoded
  have code : decodeResult s lengthBranchByte 0 lengthBranchParcel.size = some (bytes, .ok
      (.BTYPE (-20#13, .Regidx 0, .Regidx 7, .BGE)) s) := decoded
  have width : bytes = 4 := by
    change some (4, (encdec_backwards 0xfe03d6e3#32).run s) = _ at code
    exact (Prod.mk.inj (Option.some.inj code)).1.symm
  simpa only [width] using code

theorem lengthBranch_sail (s : CPU) (aligned : s.pc.toNat % 2 = 0)
    (fetch : FetchPlacement s.mem s.pc) {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s)
    (loaded : ∀ j < lengthBranchParcel.size, s.mem.read8 (s.pc + BitVec.ofNat 64 j) =
      lengthBranchByte j) :
    let next := (Crypto.AES128CTR.RISCV64.Op.branchNonnegative 7#5 (-20#64)).step s
    ∃ out, SeedRun 0 m s [[.fetch s.pc 4]] out next ∧ StateAgrees out next ∧
      SystemRegistersAgree m out := by
  have ready : ScalarBoard (resumeRAM m s.mem) := board.replaceRAM _
  have decoded := decodeFetched_of_chunk (chunk := lengthBranchParcel) loaded (lengthBranchAST (resumeRAM m s.mem) ready.decode)
  exact signedBranch_sail s 7#5 (-20#13) (evenAddress_add aligned (by decide)) fetch board view decoded

theorem lengthBranch_borrowed (s : CPU) (fetch : FetchPlacement s.mem s.pc)
    (loaded : ∀ j < lengthBranchParcel.size, s.mem.read8 (s.pc + BitVec.ofNat 64 j) = lengthBranchByte j)
    {scope : Crypto.Baseline.BorrowScope} :
    ScopedSeedPhase scope s ((Crypto.AES128CTR.RISCV64.Op.branchNonnegative 7#5 (-20#64)).step s) :=
  ScopedSeedPhase.branch fetch
    (fun m board => ⟨.BTYPE (-20#13, .Regidx 0, .Regidx 7, .BGE),
      decodeFetched_of_chunk (chunk := lengthBranchParcel) loaded (lengthBranchAST m board), rfl⟩) (by decide +kernel)

theorem lengthBranch_borrowedObserved (s : CPU) (fetch : FetchPlacement s.mem s.pc)
    (loaded : ∀ j < lengthBranchParcel.size, s.mem.read8 (s.pc + BitVec.ofNat 64 j) = lengthBranchByte j)
    {scope : Crypto.Baseline.BorrowScope}
    (rights : Crypto.HMACSHA256.RISCV64.ScopedPermissions scope s.mem) :
    SeedBorrowedTrace scope.protected s [[Crypto.RISCV64.Access.fetch s.pc 4]]
      ((Crypto.AES128CTR.RISCV64.Op.branchNonnegative 7#5 (-20#64)).step s) := by
  have code (j : Nat) (bound : j < 4) : scope.protected (s.pc + BitVec.ofNat 64 j) :=
    rights.exec _ ((Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp fetch.2.2 j bound)
  exact .branch ⟨code, fetch, (fun m board => ⟨.BTYPE (-20#13, .Regidx 0, .Regidx 7, .BGE),
    decodeFetched_of_chunk (chunk := lengthBranchParcel) loaded (lengthBranchAST m board), rfl⟩), by decide +kernel⟩


end Crypto.SHA512Block.RISCV64
