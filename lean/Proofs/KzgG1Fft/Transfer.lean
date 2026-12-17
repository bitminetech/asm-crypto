import Proofs.KzgG1Fft.Engine

set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Crypto.Kzg.G1Fft
open Crypto.Baseline (Address Region)
open Crypto.BlsG1Neg (copiedMemory)

def wordAt (p : Address) (i : Nat) := p + BitVec.ofNat 64 (8*i)

theorem wordAt_next (p : Address) (i : Nat) : wordAt p (i+1) = wordAt p i + 8#64 := by
  rw [wordAt,wordAt,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]

theorem wordAt_branch (i : Nat) (hi : i < 18) :
    BitVec.ofNat 64 (8*i) + 8#64 < 144#64 ↔ i+1 < 18 := by
  rw [BitVec.lt_def,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

theorem pointer_branch (p : Address) (limit : p.toNat + 144 < 2^64) (i : Nat) (hi : i < 18) :
    wordAt p i + 8#64 < p + 144#64 ↔ i+1 < 18 := by
  simp only [wordAt,BitVec.lt_def,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

def transferWord (a b : Region) (m : Arm64.Memory) (i : Nat) :=
  m.write64 (wordAt b.base i) (m.read64 (wordAt a.base i))

theorem copied_step (a b : Region) (m : Arm64.Memory) (i n : Nat) :
    copiedMemory (n+1) m (wordAt a.base i) (wordAt b.base i) =
      copiedMemory n (transferWord a b m i) (wordAt a.base (i+1)) (wordAt b.base (i+1)) := by
  rw [copiedMemory,wordAt_next,wordAt_next]
  rfl

/-- One position in the 18-word transfer. Each ISA proves this from its
    decoded loads, stores, increment and back edge on the two native states. -/
structure Transfer (S E : Type) where
  src : Region
  dst : Region
  memory : S → Bool → Arm64.Memory
  atWord : S → Nat → Prop
  path : S → List E → S → Prop
  append : ∀ {s t u a b}, path s a t → path t b u → path s (a ++ b) u
  step : ∀ {i s}, i < 18 → atWord s i →
    ∃ t e, path s e t ∧ e.length ≤ 5 ∧ atWord t (i+1) ∧
      ∀ z, memory t z = transferWord src dst (memory s z) i

namespace Transfer
variable {S E : Type} (T : Transfer S E)

theorem remaining {s : S} {i n : Nat} (total : i+(n+1) = 18) (start : T.atWord s i) :
    ∃ t e, T.path s e t ∧ e.length ≤ (n+1)*5 ∧ T.atWord t 18 ∧
      ∀ z, T.memory t z = copiedMemory (n+1) (T.memory s z) (wordAt T.src.base i) (wordAt T.dst.base i) := by
  induction n generalizing s i with
  | zero =>
    obtain ⟨t,e,path,size,after,mem⟩ := T.step (by omega) start
    rw [total] at after
    exact ⟨t,e,path,size,after,mem⟩
  | succ n ih =>
    obtain ⟨t,e,path,size,after,mem⟩ := T.step (by omega) start
    obtain ⟨u,f,rest,bound,done,out⟩ := ih (by omega : i+1+(n+1) = 18) after
    refine ⟨u,e++f,T.append path rest,by rw [List.length_append];omega,done,?_⟩
    intro z
    rw [out,mem,← copied_step]

theorem complete {s : S} (start : T.atWord s 0) (sv : T.src.Valid) (dv : T.dst.Valid)
    (sw : T.src.bytes = 144) (dw : T.dst.bytes = 144) (sep : T.src.Disjoint T.dst) :
    ∃ t e, T.path s e t ∧ e.length ≤ 90 ∧ T.atWord t 18 ∧
      ∀ z, Copied T.src T.dst (T.memory s z) (T.memory t z) := by
  obtain ⟨t,e,path,size,after,mem⟩ := T.remaining (n := 17) rfl start
  refine ⟨t,e,path,size,after,?_⟩
  intro z
  rw [mem]
  simp only [wordAt,Nat.mul_zero,BitVec.add_zero]
  exact copied _ sv dv sw dw sep

#print axioms complete
end Transfer
end Crypto.Kzg.G1Fft
