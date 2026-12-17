import Proofs.KzgFk20.X86PadRound
import Proofs.KzgFk20.PadSpec
import Proofs.BlsG1Mul.X86InfinityTrace

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.X86_64
open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace observes_eq parent_trace_append)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : Cpu} {c : Pad} {i j k off : Nat}

open Crypto.Baseline (Region)
open EthLib.Cryptography.Kzg (TrustedSetup)
namespace Session
variable {w : Session} {b b' : Bool} {es fs : Events} {e : Nat}

def rounds : Nat → Cpu → Cpu
  | 0, s => s
  | d+1, s => rounds d (padRound s)

def fillTrace : Nat → Cpu → Events
  | 0, _ => []
  | d+1, s => padTrace s ++ fillTrace d (padRound s)

def fillCost (d : Nat) := 47 * d

structure Filled (w : Session) (b : Bool) (s t : Cpu) (es : Events) (e : Nat) : Prop where
  path : w.Parent b s es t
  done : w.At b t 369 128
  saved : Preserved w.req w.frame (view s) (view t)
  result : ∀ (st : TrustedSetup) (m : Arm64.Memory), Building w.req st m (view s) e →
    Building w.req st m (view t) 128

theorem Filling.many (h : w.Filling b s e) (lo : 63 ≤ e) (d : Nat) (total : e+d = 128) :
    w.Filled b s (rounds d s) (fillTrace d s) e := by
  induction d generalizing e s with
  | zero =>
    have eq : e = 128 := by omega
    subst e
    exact ⟨.nil _,by simpa [rounds] using h.here,.same rfl,fun _ _ a => a⟩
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
    (pc : s.rip = w.base + word 170) (one : One (view s) w.source) :
    w.Parent b s (parentTrace Crypto.Kzg.Fk20.X86_64.padStart s) (execute Crypto.Kzg.Fk20.X86_64.padStart s) ∧
    w.Filling b (execute Crypto.Kzg.Fk20.X86_64.padStart s) 63 ∧
    view (execute Crypto.Kzg.Fk20.X86_64.padStart s) = view s := by
  obtain ⟨path,first,mem⟩ := a.padStart h pc
  exact ⟨path,⟨first,by rw [mem];exact one⟩,mem⟩

#print axioms Filling.many
#print axioms Filling.many_pair

end Session

end Crypto.Kzg.Fk20.X86_64
