import Proofs.KzgFk20.Progress

set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Crypto.Kzg.Fk20
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.BlsG1Mul.Standard.RISCV64 (infinityWord InfinityLoaded)
open Crypto.Kzg.G1Fft (pointSlot wordAt)
open Crypto.Kzg.BatchInverse (Stack load_same)
open EthLib.Cryptography.Kzg (TrustedSetup)

def padMemory (m : Arm64.Memory) (p : Address) := writeWords m p infinityWord
def One (m : Arm64.Memory) (p : Address) := ∀ j, j < 6 → m.read64 (wordAt p j) = infinityWord j

variable {r : Request} {st : TrustedSetup} {m n : Arm64.Memory} {f : Stack}
  {a : Region} {p : Address} {e i j : Nat}

theorem pad_zero (m : Arm64.Memory) (p : Address) : padMemory m p 0 = m := rfl

theorem pad_step (m : Arm64.Memory) (p : Address) (i : Nat) :
    padMemory m p (i+1) = (padMemory m p i).write64 (wordAt p i) (infinityWord i) := rfl

theorem pad_loaded (m : Arm64.Memory) (p : Address) : InfinityLoaded (padMemory m p 18) p :=
  fun j hj => writeWords_word m p infinityWord 18 j hj (by decide)

theorem pad_outside (v : a.Valid) (w : a.bytes = 144) (hi : i ≤ 18) (off : ¬a.Contains p) :
    (padMemory m a.base i).cells p = m.cells p :=
  writeWords_outside _ _ _ _ _ (Nat.le_trans (by omega) (caller_outside_delta _ v p off))

theorem One.keep (h : One m p) (v : (Region.mk p 48).Valid)
    (same : ∀ q, (Region.mk p 48).Contains q → n.cells q = m.cells q) : One n p :=
  fun j hj => (load_same _ v (8*j) (by change 8*j+8 ≤ 48;omega) same).trans (h j hj)

theorem One.padding (h : One m p) (v : (Region.mk p 48).Valid) (av : a.Valid) (w : a.bytes = 144)
    (away : (Region.mk p 48).Disjoint a) (hi : i ≤ 18) :
    One (padMemory m a.base i) p :=
  h.keep v (fun q hq => pad_outside av w hi (fun hit => away q ⟨hq,hit⟩))

theorem second_axis (hj : j < 6) : infinityWord (6+j) = infinityWord j := by
  interval_cases j <;> rfl

theorem third_axis (j : Nat) : infinityWord (12+j) = 0#64 := by
  rw [Nat.add_comm]
  rfl

theorem pad_frame (l : Layout r f) (he : e < 128) (m : Arm64.Memory) :
    ReturnFrame r f m (padMemory m (pointSlot r.points e).base 18) (pointSlot r.points e).Contains :=
  ⟨fun _ _ off => pad_outside (l.valid.point he) rfl (le_refl _) off⟩

theorem Building.pad (h : Building r st m n e) (l : Layout r f) (lo : 63 ≤ e) (he : e < 128) :
    Building r st m (padMemory n (pointSlot r.points e).base 18) (e+1) :=
  h.zero l.valid lo he ((pad_frame l he n).keeps l) (pad_loaded _ _)

#print axioms Building.pad
end Crypto.Kzg.Fk20
