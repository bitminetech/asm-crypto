import Proofs.KzgTrustedSetupOfBytes.Frame
import Proofs.KzgTrustedSetupOfBytes.Finish

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.TrustedSetupOfBytes

open Crypto.BlsMillerLoop (Stack)

structure Answer {v : Input} (l : Layout v) (k : Stack) (m n : Arm64.Memory) (r : BitVec 64) : Prop where
  effect : Effect l.out k m n
  code : r = status v
  result : ∀ s, reference v = .ok s → Settings l.out n s

variable {v : Input} {l : Layout v} {k : Stack} {m n : Arm64.Memory}

attribute [local irreducible] reference Points.setup

theorem Answer.reject (e : Effect l.out k m n) (bad : ∀ p, ¬Decoded v p) :
    Answer l k m n 21 := by
  refine ⟨e,(status_invalid bad).symm,?_⟩
  intro s h
  obtain ⟨p,d,_⟩ := success_decoded h
  exact (bad p d).elim

theorem Answer.short (e : Effect l.out k m n) (bad : ¬Sized v) :
    Answer l k m n 21 := Answer.reject e (fun _ d => bad d.sized)

theorem Answer.success (e : Effect l.out k m n) (sized : Sized v) (done : Prefix v l.out n 8257) :
    Answer l k m n 0 := by
  obtain ⟨s,ok,hs⟩ := done.complete sized
  refine ⟨e,?_,?_⟩
  · rw [status,ok]
  · intro t eq
    rw [← Except.ok.inj (ok.symm.trans eq)]
    exact hs

#print axioms Answer.reject
#print axioms Answer.short
#print axioms Answer.success

end Crypto.Kzg.TrustedSetupOfBytes
