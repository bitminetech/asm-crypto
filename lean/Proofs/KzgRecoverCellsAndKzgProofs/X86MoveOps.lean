import Proofs.KzgRecoverCellsAndKzgProofs.X86MoveReplay
import Proofs.KzgRecoverCellsAndKzgProofs.Transfer

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Move
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk)
open Crypto.HMACSHA256.X86_64 (copyByte)
open Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64
open Crypto.X86_64.Linked (LinkedReplay)
open Blocks (Context)

inductive Site where
  | cell | forward | shifted

def Site.loop : Site → Nat
  | .cell => 314
  | .forward => 891
  | .shifted => 1117

def Site.after (a : Site) : Address := BitVec.ofNat 64 a.loop + 2#64

abbrev Path (c : Context) :=
  LinkedReplay (PointArgs.family (Calls.bytes c.adx .recover) c.base) c.auth

theorem linked (a : Site) (adx : Bool) :
    Crypto.X86_64.FieldReplay.decodeAt decodeChunk (Calls.bytes adx .recover) a.loop = some copyByte := by
  cases a <;> cases adx <;> decide +kernel

#print axioms linked
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Move
