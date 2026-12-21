import Proofs.KzgVerifyCellKzgProofBatch.X86SearchAccess

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search

open Blocks (Context Installed)
open EthLib.Cryptography.Kzg (KZGCommitment)
open X86
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64 (byteView)
open Block (out cursor row slot)

open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)
open Crypto.Kzg.BatchImages.X86_64 (record)

namespace Block

def Target (s : Cpu) : Part → Prop
  | .advance => canonical (s.rip + (-139#64)) = true
  | .test => canonical (s.rip + 150#64) = true
  | _ => True

theorem stays_live (p : Part) (s : Cpu) (live : s.ms = none) (dest : Target s p) :
    (execute (ops p) s).ms = none := by
  have keep : Arrays.Keep s (out p s) := by
    cases p with
    | reset => exact (reset_effect _ live).2.1
    | test => exact (test_effect _ live dest).2.1
    | advance => exact (advance_effect _ live dest).2.1
    | insert => exact (insert_effect _ live).2.1
    | fetch => exact (fetch_effect _ live).2.1
    | publish => exact (publish_effect _ live).2.1
  exact keep.2.2.2.2.2.2.2.trans live

def Allowed (c : Context) (p : Part) (s : Cpu) :=
  Permitted c.auth (record (c.base + BitVec.ofNat 64 (offset p)) (ops p) (accesses s p))

theorem grants {c : Context} {s : Cpu} (p : Part)
    (pc : s.rip = c.base + BitVec.ofNat 64 (offset p)) (live : s.ms = none)
    (dest : Target s p) (h : Allowed c p s) : Grants c p s := by
  apply rights_of_permissions (block_defined p) (stays_live p s live dest)
  rw [trace p s live,pc]
  exact h

end Block

def CompareAllowed (c : Context) (a b : Val) :=
  Permitted c.auth (Crypto.BlsXmd.X86_64.record (c.base + 392#64) code (compareRows a b))

private theorem compare_live {c : Context} {s t : Cpu} {a b d : Val}
    (pc : s.rip = c.base + 392#64) (can : canonical (c.base + 535#64) = true)
    (k : Compared s t a b d (s.rip + 110#64)) :
    (execute compareEnd t).ms = none := by
  have dest : canonical (t.rip + 33#64) = true := by
    rw [k.rip,pc,BitVec.add_assoc,BitVec.add_assoc]
    exact can
  rw [compare_end _ k.live dest]
  exact k.live

theorem compare_rights {c : Context} {s : Cpu}
    (pc : s.rip = c.base + 392#64) (live : s.ms = none)
    (can : canonical (c.base + 535#64) = true) (allowed : CompareAllowed c (first s) (second s)) :
    Native.Rights c.auth s code := by
  apply rights_of_permissions comparison_defined
  · rw [code,execute_append]
    exact compare_live (c := c) pc can (compare_all _ live)
  · change Permitted c.auth (rangeEvents code s)
    rw [compare_events s live,pc]
    exact allowed

#print axioms Block.grants
#print axioms compare_rights
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search
