import Proofs.Secp256k1Verify.ARMLiftArgs

namespace Crypto.Secp256k1.Verify.ARM64
open Arm64 (State)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open ECDH.ARM64 (run_append)

def liftBase (base : BitVec 64) := base + destination (operation 0)
def liftStart (s : State) := enter 0 (pointed s)
def entrance (s : State) :=
  (decodedEvents saveCode s ++ decodedEvents pointers (framed s)) ++ decodedEvents [transfer 0] (pointed s)

structure Launch (base : BitVec 64) (s : State) : Prop where
  initial : Initial base s
  image : (program base ()).CodeLoaded s.mem

attribute [local irreducible] runDecoded decodedEvents framed enter
variable {base s}

theorem Launch.called (h : Launch base s) : Entered 0 base (pointed s) (liftStart s) :=
  transfer_effect 0 (pointed_effect h.initial).pc

theorem Launch.replay (h : Launch base s) : LinkedExecution (program base) s (entrance s) (liftStart s) := by
  have front := opening_replay h.initial h.image
  have p := pointed_effect h.initial
  have pc : (framed s).pc = base + 32#64 := by
    rw [(framed_effect h.initial).pc,h.initial.pc]
  have mid : LinkedExecution (program base) (framed s) (decodedEvents pointers (framed s)) (pointed s) := by
    obtain ⟨_,path⟩ := fragment_replay pointers_checked pc (front.keeps_code h.image) p.live
    rw [← path.decoded_events]
    exact replay_linked (imageAt := program base) (routine := ()) path (checkStraightLine_permitted pointers_checked)
  have start := front.append mid
  apply start.append
  exact transfer_replay 0 p.pc p.live (start.keeps_code h.image)

theorem Launch.public {t} (h : Launch base s) (g : Launch base t)
    (stack : s.sp = t.sp) : entrance s = entrance t := by
  have p := pointed_effect h.initial
  have q := pointed_effect g.initial
  have pc := h.initial.pc.trans g.initial.pc.symm
  have one := save_public h.initial g.initial stack
  have f := framed_effect h.initial
  have z := framed_effect g.initial
  have two := pointers_public (f.pc.trans (by rw [z.pc,pc])) (by rw [f.stack,z.stack,stack])
  have three := transfer_public 0 (p.pc.trans q.pc.symm) (by rw [p.stack,q.stack,stack])
  rw [entrance,entrance,one,two,three]

theorem entrance_cost (s : State) : 0 < (entrance s).length ∧ (entrance s).length ≤ 24 := by
  simp only [entrance,List.length_append,Crypto.HMACSHA256.ARM64.decodedEvents_length]
  decide +kernel

end Crypto.Secp256k1.Verify.ARM64
