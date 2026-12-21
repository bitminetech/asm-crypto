import Proofs.KzgVerifyCellKzgProofBatch.X86Blocks
import Proofs.KzgVerifyCellKzgProofBatch.CountPath

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Blocks

open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Crypto.Baseline (Address Authority)
open CountChecks (checks Frame frame)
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
  text : CodeAuthority (Calls.bytes adx .verify) base auth
  mismatch : canonical (base + 2352#64) = true

def Installed (c : Context) (s : Cpu) : Prop :=
  loaded (Calls.bytes c.adx .verify) c.base s

abbrev Path (c : Context) :=
  LinkedReplay (family (Calls.bytes c.adx .verify) c.base) c.auth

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

theorem compare {l : Layout} {v : Input} {stack : Address}
    (valid : CountChecks.Valid v stack l.ptr (frame s))
    (entry : s.rip = c.base + 71#64) (image : Installed c s)
    (grants : ∀ k t, frame t = frame s → t.rip = c.base + checks.enter k →
      Allowed c (.compare k) t) :
    Path c s (checks.run c.base s).2 (checks.run c.base s).1 := by
  have rule := CountChecks.rule v c.base stack l.ptr c.mismatch
  apply rule.replay (Path c) (fun a b => a.append b) s valid entry
  intro k t fr pos
  have mem : t.mem = s.mem := congrArg Frame.mem fr
  apply step (.compare k) (s := t) (c := c) pos (sameImage image mem)
  exact grants k t fr pos

#print axioms keep
#print axioms compare
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Blocks
