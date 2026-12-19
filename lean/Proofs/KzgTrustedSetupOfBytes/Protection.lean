import Proofs.KzgTrustedSetupOfBytes.Answer
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.TrustedSetupOfBytes

set_option maxHeartbeats 650000
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.BlsMillerLoop (Stack)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)

variable {v : Input} {l : Layout v} {k : Stack} {sc : BorrowScope} {code out : Address}
  {m n o : Arm64.Memory}

structure Protection (l : Layout v) (sc : BorrowScope) (k : Stack) : Prop where
  lagrange : ∀ p, l.lagrange.area.Contains p → sc.shared p
  monomial : ∀ p, l.monomial.area.Contains p → sc.shared p
  second : ∀ p, l.second.area.Contains p → sc.shared p
  writes : ∀ p, sc.exclusive p ↔ (settings l.out).Contains p ∨ k.full.Contains p
  distinct : ∀ p, sc.shared p → ¬sc.exclusive p

structure Post (l : Layout v) (sc : BorrowScope) (k : Stack)
    (m n : Arm64.Memory) (code : Address) : Prop where
  statusEq : code = status v
  ethlib : ∀ setup, reference v = .ok setup → Settings l.out n setup
  frame : ∀ p, sc.protected p → ¬(settings l.out).Contains p → ¬k.full.Contains p → n.cells p = m.cells p

attribute [local irreducible] reference Points.setup pack block
set_option backward.isDefEq.respectTransparency true

theorem Settings.keep {s : EthLib.Cryptography.Kzg.TrustedSetup} (h : Settings out n s)
    (valid : (settings out).Valid) (same : ∀ q, (settings out).Contains q → o.cells q = n.cells q) :
    Settings out o s := by
  obtain ⟨p,setup,a,b,c⟩ := h
  have keepPoint (d : Nat) (fits : d + 144 ≤ 1198368) :
      BlsG1Double.readPoint o (out + BitVec.ofNat 64 d) =
        BlsG1Double.readPoint n (out + BitVec.ofNat 64 d) := by
    let slot := regionSlice (settings out) d 144
    have valid' : slot.Valid := regionSlice_valid _ d 144 valid fits
    have hold : ∀ q, slot.Contains q → o.cells q = n.cells q :=
      fun q hit => same q (regionSlice_inside _ d 144 valid fits q hit)
    simpa only [slot, regionSlice, settings] using G1Fft.same_point (m := n) (t := o) valid' rfl hold
  refine ⟨p,setup,?_,?_,?_⟩
  · intro i
    have hi : i.val < 4096 := i.isLt
    have fits : (144 : Nat) * i.val + 144 ≤ 1198368 := by omega
    have eq := keepPoint _ fits
    rw [eq]
    exact a i
  · intro i
    have fits : (589824 : Nat) + (144 : Nat) * i.val + 144 ≤ 1198368 := by omega
    have eq := keepPoint _ fits
    rw [eq]
    exact b i
  · intro i
    have fit : (1179648 : Nat) +  (288 : Nat) * i.val + 288 ≤ 1198368 := by omega
    have eq := same_g2 (m := n) (n := o) (regionSlice_valid (settings out) ((1179648 : Nat) +  (288 : Nat) * i.val) 288 valid fit) rfl
      (fun p hit => same p (regionSlice_inside (settings out) ((1179648 : Nat) +  (288 : Nat) * i.val) 288 valid fit p hit))
    simp only [regionSlice, settings] at eq
    rw [eq]
    exact c i

theorem Protection.publish (p : Protection l sc k) (room : Space l k)
    (a : Answer l k m n code) (same : ∀ q, sc.protected q → n.cells q = o.cells q) :
    Post l sc k m o code :=
  ⟨a.code,fun s eq => (a.result s eq).keep room.valid.valid
      (fun q hit => (same q (.inr ((p.writes q).mpr (.inl hit)))).symm),
    fun q held away outside => (same q held).symm.trans (a.effect.outside q outside away)⟩

#print axioms Settings.keep
#print axioms Protection.publish

end Crypto.Kzg.TrustedSetupOfBytes
