import Proofs.KzgFk20.ARMPadRound
import Proofs.KzgFk20.PadSpec

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : State} {c : Pad} {i j k off : Nat}

open Crypto.Baseline (Region)
open EthLib.Cryptography.Kzg (TrustedSetup)
namespace Session
variable {w : Session} {b b' : Bool} {es fs : Events} {e : Nat}

def rounds : Nat → State → State
  | 0, s => s
  | d+1, s => rounds d (padRound s)

def fillTrace : Nat → State → Events
  | 0, _ => []
  | d+1, s => padTrace s ++ fillTrace d (padRound s)

def fillCost (d : Nat) := 27 * d

structure Filled (w : Session) (b : Bool) (s t : State) (es : Events) (e : Nat) : Prop where
  path : w.Parent b s es t
  done : w.At b t 280 128
  saved : Preserved w.req w.frame (view s) (view t)
  result : ∀ (st : TrustedSetup) (m : Arm64.Memory), Building w.req st m (view s) e →
    Building w.req st m (view t) 128

theorem Filling.many (h : w.Filling b s e) (lo : 63 ≤ e) (d : Nat) (total : e+d = 128) :
    w.Filled b s (rounds d s) (fillTrace d s) e := by
  induction d generalizing e s with
  | zero =>
    have eq : e = 128 := by omega
    subst e
    exact ⟨.nil _ h.here.mark.live,by simpa [rounds] using h.here,.same rfl,fun _ _ a => a⟩
  | succ d ih =>
    obtain ⟨path,after,frame,out⟩ := h.run (by omega) lo
    have rest := ih after (by omega) (by omega)
    exact ⟨path.append rest.path,rest.done,frame.trans rest.saved,
      fun st m a => rest.result st m (out st m a)⟩

theorem Filling.many_pair (h : w.Filling b s e) (g : w.Filling b' t e)
    (lo : 63 ≤ e) (d : Nat) (total : e+d = 128) :
    fillTrace d s = fillTrace d t ∧ (fillTrace d s).length = fillCost d := by
  induction d generalizing e s t with
  | zero => exact ⟨rfl,rfl⟩
  | succ d ih =>
    have he : e < 128 := by omega
    have one := h.trace g he
    have more := ih (h.run he lo).2.1 (g.run he lo).2.1 (by omega) (by omega)
    constructor
    · rw [fillTrace,fillTrace,one.1,more.1]
    · rw [fillTrace,List.length_append,one.2,more.2]
      unfold fillCost
      omega

theorem Ready.fill_start (a : w.Ready b s) (h : Working w.req w.frame s)
    (pc : s.pc = w.base + word 168) (one : One (view s) w.source) :
    w.Parent b s (decodedEvents Crypto.Kzg.Fk20.ARM64.padStart s) (runDecoded Crypto.Kzg.Fk20.ARM64.padStart s) ∧
    w.Filling b (runDecoded Crypto.Kzg.Fk20.ARM64.padStart s) 63 ∧
    view (runDecoded Crypto.Kzg.Fk20.ARM64.padStart s) = view s := by
  obtain ⟨path,first,mem⟩ := a.padStart h pc
  exact ⟨path,⟨first,by rw [mem];exact one⟩,mem⟩

#print axioms Filling.many
#print axioms Filling.many_pair

end Session

end Crypto.Kzg.Fk20.ARM64
