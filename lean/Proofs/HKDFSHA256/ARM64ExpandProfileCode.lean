import Proofs.HKDFSHA256.ARM64ExpandProfileGuard

namespace Crypto.HKDFSHA256.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (Routine)
open Crypto.HMACSHA256.ARM64
open Crypto.HMACSHA256.KeyProfile (System armKey)
open Crypto.HMACSHA256.FinishProfile (armFinish)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

structure ExpandImages (fast : Bool) (os : System) (base : Addr) (m : Arm64.Memory) : Prop where
  wrapper : (expandProgram base).CodeLoaded m
  key : (programAt (armKey os fast) (expandProfileKeyBase base)).CodeLoaded m
  finish : (programAt (armFinish os fast) (expandProfileFinishBase base)).CodeLoaded m
  sha : (finishSHAProgram fast (expandProfileSHA fast os base)).CodeLoaded m

theorem ProfileExpandCaller.images {fast os base s b prk info length authority}
    (c : ProfileExpandCaller fast os base s b prk info length authority) :
    ExpandImages fast os base s.mem :=
  ⟨c.loaded, c.keyLoaded, c.finishLoaded, c.shaLoaded⟩

theorem ExpandImages.localSteps {fast os base s out trace}
    (images : ExpandImages fast os base s.mem) (run : ProfileExpandLocal base s trace out) :
    ExpandImages fast os base out.mem :=
  ⟨run.keeps_code images.wrapper, run.keeps_code images.key, run.keeps_code images.finish, run.keeps_code images.sha⟩

private theorem preserve {p : Arm64.Program} {m n : Arm64.Memory} (loaded : p.CodeLoaded m)
    (same : ∀ i < p.code.length, n.cells (p.base + BitVec.ofNat 64 i) = m.cells (p.base + BitVec.ofNat 64 i)) :
    p.CodeLoaded n := by
  obtain ⟨aligned, fits, atByte⟩ := codeLoaded_iff.mp loaded
  apply codeLoaded_iff.mpr
  refine ⟨aligned, fits, ?_⟩
  intro j hj
  simpa only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, same j hj] using atByte j hj

private theorem image_cell (r : Routine) (base : Addr) (m : Arm64.Memory)
    (loaded : (programAt r base).CodeLoaded m) (j : Nat) (hj : j < (programAt r base).code.length) :
    (⟨base, r.image.size⟩ : Region).Contains (base + BitVec.ofNat 64 j) := by
  have size : (programAt r base).code.length = r.image.size := by simp [programAt]
  have fits := (codeLoaded_iff.mp loaded).2.1
  change base.toNat + (programAt r base).code.length ≤ 2 ^ 64 at fits
  rw [size] at fits hj
  exact caller_region_contains_offset ⟨base, r.image.size⟩ fits j hj

theorem ExpandImages.kept {fast os base m n}
    (images : ExpandImages fast os base m)
    (shaValid : (profileSHAText fast os (expandProfileKeyBase base)).Valid)
    (same : ∀ p, expandProfileCode fast os base p → n.cells p = m.cells p) :
    ExpandImages fast os base n := by
  refine ⟨preserve images.wrapper ?_, preserve images.key ?_, preserve images.finish ?_, preserve images.sha ?_⟩
  · intro j hj
    have hit := image_cell expand (routineAddress base expand) m images.wrapper j hj
    exact same _ (.inl hit)
  · intro j hj
    have hit := image_cell (armKey os fast) (expandProfileKeyBase base) m images.key j hj
    exact same _ (.inr (.inl hit))
  · intro j hj
    have hit := image_cell (armFinish os fast) (expandProfileFinishBase base) m images.finish j hj
    exact same _ (.inr (.inr (.inl hit)))
  · intro j hj
    apply same
    right; right; right
    cases fast
    · exact caller_region_contains_offset _ shaValid j (Nat.lt_of_lt_of_le hj
        (by change (Crypto.ARM64.Imported.program 0#64).code.length ≤ 896; decide +kernel))
    · exact caller_region_contains_offset _ shaValid j hj

end Crypto.HKDFSHA256.ARM64
