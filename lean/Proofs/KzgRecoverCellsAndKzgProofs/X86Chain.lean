import Proofs.KzgRecoverCellsAndKzgProofs.X86Blocks

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Blocks

open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Crypto.Baseline (Address Authority)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Block (family)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

structure Context where
  base : Address
  adx : Bool
  auth : Authority
  text : CodeAuthority (Calls.bytes adx .recover) base auth
  mismatch : canonical (base + 1374#64) = true

def Installed (c : Context) (s : Cpu) : Prop :=
  loaded (Calls.bytes c.adx .recover) c.base s

abbrev Path (c : Context) :=
  LinkedReplay (family (Calls.bytes c.adx .recover) c.base) c.auth

def Allowed (c : Context) (k : Part) (s : Cpu) : Prop :=
  Crypto.Kzg.CellChallenge.X86_64.Ready c.auth s (code k)

variable {c : Context} {s t : Cpu}

theorem keep {log} (path : Path c s log t) (image : Installed c s) : Installed c t :=
  path.keeps_code c.text image

theorem step (k : Part) (pos : s.rip = c.base + BitVec.ofNat 64 (offset k))
    (image : Installed c s) (grants : Allowed c k s) :
    Path c s (rangeEvents (code k) s) (execute (code k) s) :=
  replay c.adx k s pos c.text image grants

theorem sameImage (image : Installed c s) (eq : t.mem = s.mem) : Installed c t := by
  unfold Installed loaded
  rw [eq]
  exact image

#print axioms keep
#print axioms step
#print axioms sameImage
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Blocks
