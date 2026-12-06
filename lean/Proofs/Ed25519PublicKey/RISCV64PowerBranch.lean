import Proofs.Ed25519PublicKey.RISCV64BorrowedSail
import Proofs.SHA512Block.RISCV64SeedSignedBranch
import Proofs.Ed25519PublicKey.RISCV64PowerControl
import Proofs.Ed25519PublicKey.RISCV64NativePath

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open LeanRV64D LeanRV64D.Functions
open Crypto.SHA512Block.RISCV64 (signedBranch_sail SeedRun)

def powerBranchParcel := powerInstructions[46]!

theorem powerBranchParcel_exact : powerBranchParcel = #[0xe3, 0xd9, 0x04, 0xfc] := by decide +kernel

private def powerBranchByte (j : Nat) := powerBranchParcel[j]!.toBitVec

private def powerBranchImage : List (Array UInt8) := [powerBranchParcel]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem powerBranchCertificate (s : RegisterMachine) (profile : DecodeProfile s) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk powerBranchImage s 0 := by
  sail_decode32 (0xfc04d9e3#32) in s under profile as aesInstruction
    agrees (Crypto.AES128CTR.RISCV64.decodeChunk powerBranchParcel)

private theorem powerBranchProjected (bytes : Nat) (ast : instruction)
    (checked : aesInstruction (bytes, ast) = some
      (Crypto.AES128CTR.RISCV64.Op.branchNonnegative 9#5 (-46#64))) :
    ast = .BTYPE (-46#13, .Regidx 0, .Regidx 9, .BGE) := by
  unfold aesInstruction at checked
  split at checked
  · simp at checked
  · simp at checked
  · simp at checked
  next off reg equation =>
    have same := Option.some.inj checked
    have parts := Crypto.AES128CTR.RISCV64.Op.branchNonnegative.inj same
    have offset : off = -46#13 := by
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

private theorem powerBranchAST (s : RegisterMachine) (profile : DecodeProfile s) :
    decodeResult s powerBranchByte 0 powerBranchParcel.size =
       some (4, .ok (.BTYPE ((-46#13), .Regidx 0, .Regidx 9, .BGE)) s) := by
  obtain ⟨bytes, ast, op, decoded, projected, legacy⟩ := powerBranchCertificate s profile
  have fixed : Crypto.AES128CTR.RISCV64.decodeChunk powerBranchImage[0]! =
      some (.branchNonnegative 9#5 (-46#64)) := by decide +kernel
  rw [fixed] at legacy
  have same := Option.some.inj legacy
  subst op
  rw [powerBranchProjected bytes ast projected] at decoded
  have code : decodeResult s powerBranchByte 0 powerBranchParcel.size = some (bytes, .ok
      (.BTYPE (-46#13, .Regidx 0, .Regidx 9, .BGE)) s) := decoded
  have width : bytes = 4 := by
    change some (4, (encdec_backwards 0xfc04d9e3#32).run s) = _ at code
    exact (Prod.mk.inj (Option.some.inj code)).1.symm
  simpa only [width] using code

theorem powerBranch_sail (s : CPU) (aligned : s.pc.toNat % 2 = 0)
    (fetch : FetchPlacement s.mem s.pc) {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s)
    (loaded : ∀ j < powerBranchParcel.size, s.mem.read8 (s.pc + BitVec.ofNat 64 j) =
      powerBranchByte j) :
    let next := (Crypto.AES128CTR.RISCV64.Op.branchNonnegative 9#5 (-46#64)).step s
    ∃ out, SeedRun 0 m s [[.fetch s.pc 4]] out next ∧ StateAgrees out next ∧
      SystemRegistersAgree m out := by
  have ready : ScalarBoard (resumeRAM m s.mem) := board.replaceRAM _
  have decoded := decodeFetched_of_chunk (chunk := powerBranchParcel) loaded (powerBranchAST (resumeRAM m s.mem) ready.decode)
  exact signedBranch_sail s 9#5 (-46#13) (evenAddress_add aligned (by decide)) fetch board view decoded

theorem powerBranch_borrowed (s : CPU) (fetch : FetchPlacement s.mem s.pc)
    (loaded : ∀ j < powerBranchParcel.size, s.mem.read8 (s.pc + BitVec.ofNat 64 j) = powerBranchByte j)
    {scope : Crypto.Baseline.BorrowScope} (rights : Crypto.HMACSHA256.RISCV64.ScopedPermissions scope s.mem) :
    BorrowedSailTrace scope.protected s [[.fetch s.pc 4]]
      ((Crypto.AES128CTR.RISCV64.Op.branchNonnegative 9#5 (-46#64)).step s) :=
  borrowedFetchOnly (op := .core (.core (.branchNonnegative 9#5 (-46#64)))) fetch rfl (by decide +kernel)
    (fun m board => ⟨.BTYPE (-46#13, .Regidx 0, .Regidx 9, .BGE),
      decodeFetched_of_chunk (chunk := powerBranchParcel) loaded (powerBranchAST m board), rfl⟩) rights

end Crypto.Ed25519.PublicKey.RISCV64
