import Proofs.Secp256k1ECDH.X86MulRun

namespace Crypto.Secp256k1.ECDH.X86_64
open Crypto.Secp256k1.PublicKey (valid generator)

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)

set_option maxRecDepth 23000
set_option maxHeartbeats 2100000

def affineEntered (s : Cpu) := Child.affine.entered s

theorem enter_affine {base : Val} {a : Authority} {s t : Cpu} {p : PointMul.Point}
    [Prefix s] (c : Entry base a s) (place : Placement base a s) (yes : valid (inputValue s) = true)
    (r : PointMul.X86_64.Result (mulEntered s) t p) :
    ChildEntered .affine base t (affineEntered t) :=
  Child.affine.entry (mul_return_pc c place yes r) r.live
    (place.canonicalCode _ (by decide +kernel))

theorem affine_call_replay {base : Val} {a : Authority} {s t : Cpu} {p : PointMul.Point}
    {events : List Crypto.X86_64.Event} [Prefix s] (c : Entry base a s) (place : Placement base a s)
    (yes : valid (inputValue s) = true)
    (r : PointMul.X86_64.Result (mulEntered s) t p)
    (path : LinkedReplay (family base) a s events t) :
    LinkedReplay (family base) a s (events ++ Child.affine.events t) (affineEntered t) := by
  have rights := c.executable .main
  have code := path.keeps_code ⟨rights.code, rights.separate⟩ (c.code .main)
  exact path.append (Child.affine.replay (mul_return_pc c place yes r) r.live code rights
    (call_slot c (mul_return_stack c place yes r)))

end Crypto.Secp256k1.ECDH.X86_64
