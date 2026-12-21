import Proofs.KzgRecoverCellsAndKzgProofs.X86TransformRun
import Proofs.KzgVerifyCellKzgProofBatch.TotalClear
import Proofs.KzgVerifyCellKzgProofBatch.X86RepeatByte

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Clear
open Crypto.Baseline (Address)

inductive Site where
  | extended | coefficients

def Site.start : Site → Nat
  | .extended => 256
  | .coefficients => 781

def Site.loop : Site → Nat
  | .extended => 270
  | .coefficients => 795

def Site.after (a : Site) : Address := BitVec.ofNat 64 a.loop + 2#64

def Site.area : Site → Arena.Area
  | .extended => .extended
  | .coefficients => .coefficients


open X86 Crypto.X86_64
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64.Linked (Family LinkedReplay)
open Crypto.X86_64.FieldReplay (fetch_loaded)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Blocks (Context Installed)

open Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Clear (repeatByte family writes empty store)

abbrev Path (c : Context) :=
  LinkedReplay (family (Calls.bytes c.adx .recover) c.base) c.auth

variable {c : Context} {s t : Cpu} {log : List Event}

theorem linked (a : Site) (adx : Bool) :
    Crypto.X86_64.FieldReplay.decodeAt decodeChunk (Calls.bytes adx .recover) a.loop = some repeatByte := by
  cases a <;> cases adx <;> decide +kernel

theorem replay {a : Site} (pc : s.rip = c.base + BitVec.ofNat 64 a.loop) (image : Installed c s)
    (live : s.ms = none) (grant : PermittedAccesses c.auth s repeatByte (writes s)) :
    Path c s [(s.rip,repeatByte,writes s)] (X86.step repeatByte s) :=
  .step (family := family (Calls.bytes c.adx .recover) c.base) (r := none)
    live (fetch_loaded image (off := a.loop) pc (by cases a <;> decide) (linked a c.adx)) rfl rfl grant (.nil _)

#print axioms linked
#print axioms replay
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Clear
