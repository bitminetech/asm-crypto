import Proofs.SHA512OneShot.PermissionView
import Proofs.HMACSHA256.RegionSlice

namespace Crypto.Ed25519.Expand

open Crypto.Baseline
open Crypto.SHA512OneShot (memoryView PermissionView)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)

structure Memory where
  seed : Region
  output : Region
  frame : Region
  text : Region
  sha : Region
  shaText : Region

def Memory.scope (m : Memory) : BorrowScope where
  shared p := m.seed.Contains p ∨ m.text.Contains p ∨ m.sha.Contains p
  exclusive p := m.output.Contains p ∨ m.frame.Contains p

structure Memory.Layout (m : Memory) : Prop where
  seedValid : m.seed.Valid
  outputValid : m.output.Valid
  frameValid : m.frame.Valid
  textValid : m.text.Valid
  shaValid : m.sha.Valid
  shaTextInside : ∀ p, m.shaText.Contains p → m.sha.Contains p
  seedOutput : m.seed.Disjoint m.output
  seedFrame : m.seed.Disjoint m.frame
  outputFrame : m.output.Disjoint m.frame
  outputText : m.output.Disjoint m.text
  outputSha : m.output.Disjoint m.sha
  frameText : m.frame.Disjoint m.text
  frameSha : m.frame.Disjoint m.sha

local instance (region : Region) (p : Address) : Decidable (region.Contains p) :=
  inferInstanceAs (Decidable (region.base.toNat ≤ p.toNat ∧ p.toNat < region.base.toNat + region.bytes))

def Memory.policy (m : Memory) (p : Address) : Option Arm64.Perm :=
  if m.text.Contains p ∨ m.shaText.Contains p then some .rx
  else if m.frame.Contains p then some .rw
  else if m.output.Contains p then
    some { r := p == m.output.base || p == m.output.base + 31#64, w := true, x := false }
  else if m.seed.Contains p ∨ m.sha.Contains p then some .ro
  else none

theorem Memory.stable (m : Memory) (p : Address) (f : Arm64.Perm) (member : f ∈ m.policy p) :
    f.lazyFree = false := by
  unfold Memory.policy at member
  repeat' split at member
  all_goals simp [Arm64.Perm.rx, Arm64.Perm.ro, Arm64.Perm.rw] at member
  all_goals subst f; rfl

theorem Memory.viewPerm (m : Memory) (mem : Arm64.Memory) (p : Address) :
    (memoryView m.policy mem).perm p = m.policy p := by
  simp only [memoryView, Arm64.Memory.perm, Arm64.Memory.ofFn]
  cases eq : m.policy p with
  | none => rfl
  | some f =>
    unfold Memory.policy at eq
    repeat' split at eq
    all_goals simp [Arm64.Perm.rx, Arm64.Perm.ro, Arm64.Perm.rw] at eq
    all_goals subst f; rfl

theorem Memory.scoped (m : Memory) (layout : m.Layout) (mem : Arm64.Memory) :
    ScopedPermissions m.scope (memoryView m.policy mem) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p h
    rw [m.viewPerm] at h
    unfold Memory.policy at h
    split at h
    next xt =>
      exact .inl (xt.elim (fun text => .inr (.inl text)) (fun sha => .inr (.inr (layout.shaTextInside _ sha))))
    split at h
    next frame => exact .inr (.inr frame)
    split at h
    next output => exact .inr (.inl output)
    split at h
    next data => exact .inl (data.elim .inl (fun sha => .inr (.inr sha)))
    next => contradiction
  · intro p h
    rw [m.viewPerm] at h
    unfold Memory.policy at h
    split at h
    next xt =>
      exact .inl (xt.elim (fun text => .inr (.inl text)) (fun sha => .inr (.inr (layout.shaTextInside _ sha))))
    repeat' split at h
    all_goals contradiction
  · intro p h
    rw [m.viewPerm] at h
    unfold Memory.policy at h
    split at h
    · contradiction
    split at h
    next frame => exact .inr frame
    split at h
    next output => exact .inl output
    split at h <;> contradiction

theorem Memory.noSharedWrite (m : Memory) (layout : m.Layout) (p : Address)
    (held : m.scope.shared p) : ¬ m.scope.exclusive p := by
  rintro (output | frame)
  rcases held with seed | text | sha
  · exact layout.seedOutput p ⟨seed, output⟩
  · exact layout.outputText p ⟨output, text⟩
  · exact layout.outputSha p ⟨output, sha⟩
  rcases held with seed | text | sha
  · exact layout.seedFrame p ⟨seed, frame⟩
  · exact layout.frameText p ⟨frame, text⟩
  · exact layout.frameSha p ⟨frame, sha⟩

theorem Memory.writeOne (m : Memory) (layout : m.Layout) (mem : Arm64.Memory) (p : Address)
    (hit : m.scope.exclusive p) : (memoryView m.policy mem).canWrite p 1 = true := by
  have separate : ¬ (m.text.Contains p ∨ m.shaText.Contains p) := by
    rintro (text | sha)
    · exact m.noSharedWrite layout p (.inr (.inl text)) hit
    · exact m.noSharedWrite layout p (.inr (.inr (layout.shaTextInside _ sha))) hit
  simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_true, m.viewPerm, Memory.policy, if_neg separate]
  rcases hit with hit | hit
  · split <;> simp [hit, Arm64.Perm.rw]
  · simp [hit, Arm64.Perm.rw]

theorem Memory.readOne (m : Memory) (layout : m.Layout) (mem : Arm64.Memory) (p : Address)
    (hit : m.scope.shared p ∨ m.frame.Contains p ∨ p = m.output.base ∧ m.output.Contains p ∨
      p = m.output.base + 31#64 ∧ m.output.Contains p) :
    (memoryView m.policy mem).canRead p 1 = true := by
  have noLazy : (memoryView m.policy mem).isLazyFree p = false := by
    simp only [memoryView, Arm64.Memory.ofFn, Arm64.Memory.isLazyFree]
    cases eq : m.policy p with
    | none => rfl
    | some f => exact m.stable p f (by simp [eq])
  simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Bool.and_true, Arm64.Memory.allNoLazyFree,
    noLazy, Bool.not_false, m.viewPerm, Memory.policy]
  split
  · rfl
  next notCode =>
    split
    · rfl
    next notFrame =>
      split
      next out =>
        rcases hit with shared | frame | low | high
        · exact (m.noSharedWrite layout p shared (.inl out)).elim
        · exact (notFrame frame).elim
        · simp [low.1, Arm64.Perm.r]
        · simp [high.1, Arm64.Perm.r]
      next notOut =>
        rcases hit with shared | frame | low | high
        · have other : m.seed.Contains p ∨ m.sha.Contains p := by
            rcases shared with seed | text | sha
            · exact .inl seed
            · exact (notCode (.inl text)).elim
            · exact .inr sha
          simp [other, Arm64.Perm.ro]
        · exact (notFrame frame).elim
        · exact (notOut low.2).elim
        · exact (notOut high.2).elim

theorem Memory.execOne (m : Memory) (mem : Arm64.Memory) (p : Address)
    (hit : m.text.Contains p ∨ m.shaText.Contains p) :
    (memoryView m.policy mem).canExec p 1 = true := by
  simp [Arm64.Memory.canExec, Arm64.Memory.allPerm, Memory.policy, m.viewPerm, hit, Arm64.Perm.rx]

end Crypto.Ed25519.Expand
