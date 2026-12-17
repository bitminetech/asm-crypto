import Proofs.KzgG1Lincomb.Prefix

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1900000
namespace Crypto.Kzg.G1Lincomb
open EthLib.Cryptography.Bls (Fr G1 Fp)
open EthLib.Cryptography.Kzg (g1LincombPoints)

variable {n w : Nat}

def shift (p : Point) (i : Nat) : Point :=
  (List.range' 0 i).foldl (fun a _ => G1.double a) p

theorem shift_start (p : Point) : shift p 0 = p := rfl

theorem shift_next (p : Point) (i : Nat) : shift p (i+1) = (shift p i).add (shift p i) := by
  rw [self_add]
  simp [shift,List.range'_concat]

def acc (p : Vector Point n) (x : Vector Fr n) (w : Nat) :=
  foldFirst (fun a (t : Fin w) => G1.msmCombine w a t.val (sum p x t)) G1.zero

def ready (p : Vector Point n) (x : Vector Fr n) (w j : Nat) :=
  if j = 0 then G1.zero else shift (acc p x w j) 8

theorem acc_start (p : Vector Point n) (x : Vector Fr n) (w : Nat) :
    acc p x w 0 = G1.zero := rfl

theorem ready_start (p : Vector Point n) (x : Vector Fr n) (w : Nat) :
    ready p x w 0 = G1.zero := rfl

theorem ready_next (p : Vector Point n) (x : Vector Fr n) (w j : Nat) :
    ready p x w (j+1) = shift (acc p x w (j+1)) 8 := by simp [ready]

theorem acc_step (p : Vector Point n) (x : Vector Fr n) {j : Nat} (h : j < w) :
    acc p x w (j+1) =
      (ready p x w j).add (sweep (placed p x (w-1-j) n) 255).1 := by
  rw [window_sum p x (⟨j,h⟩ : Fin w)]
  unfold acc
  rw [foldFirst_step _ _ h]
  change G1.msmCombine w (acc p x w j) j _ = _
  by_cases first : j = 0
  · subst j
    rw [G1.msmCombine,if_neg (by omega),ready_start,acc_start]
  rw [G1.msmCombine,if_pos (by omega),ready,if_neg first]
  rfl

theorem acc_result (p : Vector Point n) (x : Vector Fr n) {size : Nat}
    (sufficient : required n ≤ size) :
    reference size p.toArray x.toArray = (0,some (acc p x (windows x) (windows x))) := by
  rw [reference,Vector.size_toArray,if_neg (by omega),sum_correct,acc,foldFirst_full]
  rfl

theorem acc_short (p : Vector Point n) (x : Vector Fr n) {size : Nat} (small : size < required n) :
    reference size p.toArray x.toArray = (1,none) := by
  rw [reference,Vector.size_toArray,if_pos small]

#print axioms shift_next
#print axioms acc_step
#print axioms acc_result
end Crypto.Kzg.G1Lincomb
