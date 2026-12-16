import Proofs.KzgFft.Frozen
set_option maxHeartbeats 2800000

set_option autoImplicit false
namespace Crypto.Kzg.Fft
open Crypto.Baseline (Region)
open Crypto.Kzg.BatchInverse (Stack Outside load_same scalar_same)
variable {r : Request} {f : Stack} {a : Region} {m t : Arm64.Memory}

theorem Layout.live_same (l : Layout r f) (h : Outside f.area m t)
    (v : a.Valid) (w : a.bytes = 8) (incl : ∀ p, a.Contains p → r.live p) :
    t.read64 a.base = m.read64 a.base := by
  simpa using load_same a v 0 (by omega)
    (fun p hp => h p (l.apart p (incl p hp)))

theorem Layout.length_same (l : Layout r f) (h : Outside f.area m t) :
    t.read64 r.count = m.read64 r.count :=
  l.live_same (a := r.length) h l.valid.length rfl (fun _ hp => .inl (.inr (.inl hp)))

theorem Layout.flag_same (l : Layout r f) (h : Outside f.area m t) :
    t.read64 r.flag = m.read64 r.flag :=
  l.live_same (a := r.mode) h l.valid.mode rfl (fun _ hp => .inl (.inr (.inr hp)))

theorem Layout.before (l : Layout r f) (h : Outside f.area m t) (i : r.Inputs m) :
    Represents (cells r.state t) (values r.state m (2^r.k)) := by
  intro j hj
  have b := l.state hj
  exact (scalar_same b.valid b.width
    (fun p hp => h p (l.apart p (.inr (l.valid.dataSlot hj p hp))))).trans (i.data.rep j hj)

theorem Layout.roots_before (l : Layout r f) (h : Outside f.area m t) (i : r.Inputs m) :
    Represents (cells r.roots t) (values r.roots m (2^r.k)) := by
  intro j hj
  have b := l.root hj
  exact (scalar_same b.valid b.width
    (fun p hp => h p (l.apart p (.inl (l.valid.root hj p hp))))).trans (i.roots.rep j hj)

end Crypto.Kzg.Fft
