import Proofs.BlsPairingCheck.Impact
import Proofs.BlsPairingCheck.Grants

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsPairingCheck

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)
open EthLib.Cryptography.Bls (Fp12)

variable {l : Layout} {m n : Arm64.Memory} {st : Stack} {a val : Word}
  {answer : Bool} {f : Fp12}

theorem read_stored (m : Arm64.Memory) (a val : Word) : (m.write64 a val).read64 a = val := by
  simpa [writeWords] using writeWords_word m a (fun _ => val) 1 0 (by decide) (by decide)

theorem outside_store (m : Arm64.Memory) (val : Word) (v : (⟨a,8⟩ : Region).Valid) (p : Word)
    (away : ¬(⟨a,8⟩ : Region).Contains p) : (m.write64 a val).cells p = m.cells p := by
  have off := caller_outside_delta _ v p away
  simpa [writeWords] using writeWords_outside m a (fun _ => val) 1 p off

theorem stored_impact (v : Frame l st.full) (fits : st.fits) (w : Window ⟨a,8⟩ l.scratch)
    (eq : n = m.write64 a val) : Impact l st m n := by
  subst n
  exact ⟨fun p h => outside_store m val w.valid p (fun z => h (.inl (w.inside p z))),
    fun p h => outside_store m val w.valid p (fun z =>
      v.scratchStack p ⟨Stack.local_in fits p h,w.inside p z⟩)⟩

theorem Frame.length_word (v : Frame l st.full) : Window ⟨l.queue,8⟩ l.scratch :=
  v.work_window.part 1152 8 (by change _ ≤ 4608;decide) (by decide) (by decide)

theorem Scan.header (scan : Scan l answer [] m f []) (v : Frame l st.full)
    (eq : n = m.write64 l.queue 2888#64) :
    Scan l answer [] n f [] ∧ n.read64 l.queue = 2888#64 := by
  subst n
  refine ⟨⟨scan.balance,scan.acc.keep v.acc ?_,fun _ hi => by simp at hi⟩,read_stored _ _ _⟩
  intro p hit
  apply outside_store _ _ v.length_word.valid
  exact fun z => v.acc_conjugate p ⟨hit,⟨z.1,Nat.lt_of_lt_of_le z.2 (Nat.add_le_add_left
    (by decide : 8 ≤ 576) _)⟩⟩

#print axioms read_stored
#print axioms outside_store
#print axioms stored_impact
#print axioms Frame.length_word
#print axioms Scan.header

end Crypto.BlsPairingCheck
