import Proofs.Ed25519PublicKey.RISCV64BorrowedSail
import Proofs.SHA512Block.RISCV64SeedSignedBranch
import Proofs.Ed25519PublicKey.RISCV64PointLoopControl
import Proofs.Ed25519PublicKey.RISCV64NativePath

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open LeanRV64D LeanRV64D.Functions
open Crypto.SHA512Block.RISCV64 (signedBranch_sail SeedRun)

def scalarBranchParcel := pointMulInstructions[94]!

theorem scalarBranchParcel_exact : scalarBranchParcel = #[0xe3, 0x57, 0x09, 0xfa] := by decide +kernel

private def scalarBranchByte (j : Nat) := scalarBranchParcel[j]!.toBitVec

private def scalarBranchImage : List (Array UInt8) := [scalarBranchParcel]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem scalarBranchCertificate (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk scalarBranchImage s 0 := by
  sail_decode32 (0xfa0957e3#32) in s under profile as aesInstruction
    agrees (Crypto.AES128CTR.RISCV64.decodeChunk scalarBranchParcel)

private theorem scalarBranchProjected (bytes : Nat) (ast : instruction)
    (checked : aesInstruction (bytes, ast) = some
      (Crypto.AES128CTR.RISCV64.Op.branchNonnegative 18#5 (-82#64))) :
    ast = .BTYPE (-82#13, .Regidx 0, .Regidx 18, .BGE) := by
  unfold aesInstruction at checked
  split at checked
  · simp at checked
  · simp at checked
  · simp at checked
  next off reg equation =>
    have same := Option.some.inj checked
    have parts := Crypto.AES128CTR.RISCV64.Op.branchNonnegative.inj same
    have offset : off = -82#13 := by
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

private theorem scalarBranchAST (s : RegisterMachine) (profile : DecodeProfile s) :
    decodeResult s scalarBranchByte 0 scalarBranchParcel.size =
       some (4, .ok (.BTYPE ((-82#13), .Regidx 0, .Regidx 18, .BGE)) s) := by
  obtain ⟨bytes, ast, op, decoded, projected, legacy⟩ := scalarBranchCertificate s profile
  have fixed : Crypto.AES128CTR.RISCV64.decodeChunk scalarBranchImage[0]! =
      some (.branchNonnegative 18#5 (-82#64)) := by decide +kernel
  rw [fixed] at legacy
  have same := Option.some.inj legacy
  subst op
  rw [scalarBranchProjected bytes ast projected] at decoded
  have code : decodeResult s scalarBranchByte 0 scalarBranchParcel.size = some (bytes, .ok
      (.BTYPE (-82#13, .Regidx 0, .Regidx 18, .BGE)) s) := decoded
  have width : bytes = 4 := by
    change some (4, (encdec_backwards 0xfa0957e3#32).run s) = _ at code
    exact (Prod.mk.inj (Option.some.inj code)).1.symm
  simpa only [width] using code

theorem scalarBranch_sail (s : CPU) (aligned : s.pc.toNat % 2 = 0)
    (fetch : FetchPlacement s.mem s.pc) {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s)
    (loaded : ∀ j < scalarBranchParcel.size, s.mem.read8 (s.pc + BitVec.ofNat 64 j) =
      scalarBranchByte j) :
    let next := (Crypto.AES128CTR.RISCV64.Op.branchNonnegative 18#5 (-82#64)).step s
    ∃ out, SeedRun 0 m s [[.fetch s.pc 4]] out next ∧ StateAgrees out next ∧
      SystemRegistersAgree m out := by
  have ready : ScalarBoard (resumeRAM m s.mem) := board.replaceRAM _
  have decoded := decodeFetched_of_chunk (chunk := scalarBranchParcel) loaded (scalarBranchAST (resumeRAM m s.mem) ready.decode)
  exact signedBranch_sail s 18#5 (-82#13) (evenAddress_add aligned (by decide)) fetch board view decoded

theorem scalarBranch_borrowed (s : CPU) (fetch : FetchPlacement s.mem s.pc)
    (loaded : ∀ j < scalarBranchParcel.size, s.mem.read8 (s.pc + BitVec.ofNat 64 j) = scalarBranchByte j)
    {scope : Crypto.Baseline.BorrowScope} (rights : Crypto.HMACSHA256.RISCV64.ScopedPermissions scope s.mem) :
    BorrowedSailTrace scope.protected s [[.fetch s.pc 4]]
      ((Crypto.AES128CTR.RISCV64.Op.branchNonnegative 18#5 (-82#64)).step s) :=
  borrowedFetchOnly (op := .core (.core (.branchNonnegative 18#5 (-82#64)))) fetch rfl (by decide +kernel)
    (fun m board => ⟨.BTYPE (-82#13, .Regidx 0, .Regidx 18, .BGE),
      decodeFetched_of_chunk (chunk := scalarBranchParcel) loaded (scalarBranchAST m board), rfl⟩) rights

end Crypto.Ed25519.PublicKey.RISCV64
