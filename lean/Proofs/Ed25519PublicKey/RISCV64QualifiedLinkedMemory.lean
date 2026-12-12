import Proofs.Ed25519PublicKey.RISCV64QualifiedBoundaries

namespace Crypto.Ed25519.PublicKey.RISCV64.Qualified

set_option maxRecDepth 16000
set_option maxHeartbeats 300000

open Crypto.RISCV64 (Addr CPU memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.X25519.Add.RISCV64 (memoryWords)

def Owned {base root} (events : List (List Crypto.RISCV64.Access)) :=
  ∀ e ∈ events, ∀ a ∈ e, CallAccess (scope base root) (memoryEvent a)

theorem Run.keepsSharedByte {base root : _} {env : Environment (scope base root)} {tick m s events next out}
    (ran : Run env tick m s events next out) (owned : Owned (base := base) (root := root) events)
    (layout : Layout base root) {p : Addr} (held : (scope base root).shared p) :
    out.mem.read8 p = s.mem.read8 p :=
  read8_of_cell p (ran.keepsShared owned layout.sharedSeparate held)

theorem Run.keepsSharedRead {base root : _} {env : Environment (scope base root)} {tick m s events next out}
    (ran : Run env tick m s events next out) (owned : Owned (base := base) (root := root) events)
    (layout : Layout base root) {p : Addr} (held : (scope base root).shared p) :
    out.mem.canRead p 1 = s.mem.canRead p 1 := by
  apply Crypto.ARM64.Imported.canRead_cells_eq
  intro j bound
  have z : j = 0 := by omega
  subst j
  simpa only [BitVec.add_zero] using ran.keepsShared owned layout.sharedSeparate held

private theorem multiplyTextsShared {base root p}
    (h : PointMul.RISCV64.linkedText (mulBase base) p) : (scope base root).shared p :=
  .inr (.inr (.inr (.inr (.inr (.inl h)))))

def MultiplierText.advance {base root : _} {env : Environment (scope base root)} {tick m s events next out}
    (image : MultiplierText (mulBase base) s)
    (ran : Run env tick m s events next out) (owner : Owned (base := base) (root := root) events)
    (layout : Layout base root) : MultiplierText (mulBase base) out := by
  have coef (p : Addr) (h : (PointMul.RISCV64.coefficientRegion (mulBase base)).Contains p) :
      (scope base root).shared p := .inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))
  exact ⟨ran.text owner layout image.text (fun _ h => multiplyTextsShared (.inl h)),
    ran.text owner layout image.add (fun _ h => multiplyTextsShared (.inr (.inl h))),
    ran.text owner layout image.double (fun _ h => multiplyTextsShared (.inr (.inr (.inl h)))),
    fun op => ran.text owner layout (image.addField op)
      (fun _ h => multiplyTextsShared (.inr (.inr (.inr (.inl ⟨op, by cases op <;> exact h⟩))))),
    fun op => ran.text owner layout (image.doubleField op)
      (fun _ h => multiplyTextsShared (.inr (.inr (.inr (.inr ⟨op, by cases op <;> exact h⟩))))),
    image.coefficient,
    fun p h => (ran.keepsSharedRead owner layout (coef p h)).trans (image.coefficientRead p h),
    fun i => (congrArg UInt8.ofBitVec (ran.keepsSharedByte owner layout (coef _
      (caller_region_contains_offset _ image.coefficient.noWrap i.val i.isLt)))).trans (image.coefficientLoaded i)⟩

private theorem encoderTextsShared {base root p}
    (h : encodeShared base p) : (scope base root).shared p :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))

def EncoderText.advance {base root : _} {env : Environment (scope base root)} {tick m s events next out}
    (image : EncoderText (encodeBase base) s)
    (ran : Run env tick m s events next out) (owner : Owned (base := base) (root := root) events)
    (layout : Layout base root) : EncoderText (encodeBase base) out := by
  have exp (p : Addr) (h : (PointEncode.RISCV64.exponentRegion (encodeBase base)).Contains p) :
      (scope base root).shared p := encoderTextsShared (base := base) (root := root) (.inr (.inr (.inr (.inr h))))
  have multiplyAddress : PointEncode.RISCV64.multiplyBase (encodeBase base) =
      (FePow.RISCV64.multiplierRegion (PointEncode.RISCV64.powerBase (encodeBase base))).base := by
    change encodeBase base + 1152#64 = (encodeBase base + 752#64) + 400#64
    rw [BitVec.add_assoc]
    rfl
  have multiplyInside (p : Addr)
      (h : (⟨PointEncode.RISCV64.multiplyBase (encodeBase base), 670⟩ : Region).Contains p) :
      (scope base root).shared p := by
    apply encoderTextsShared (base := base) (root := root)
    apply Or.inr
    apply Or.inr
    apply Or.inl
    change (⟨(FePow.RISCV64.multiplierRegion (PointEncode.RISCV64.powerBase (encodeBase base))).base, 670⟩ :
      Region).Contains p
    rwa [← multiplyAddress]
  refine ⟨ran.text owner layout image.text (fun _ h => encoderTextsShared (base := base) (root := root) (.inl h)),
    ran.text owner layout image.power (fun _ h => encoderTextsShared (base := base) (root := root) (.inr (.inl h))),
    ran.text owner layout image.multiply multiplyInside,
    ran.text owner layout image.freeze (fun _ h => encoderTextsShared (base := base) (root := root) (.inr (.inr (.inr (.inl h))))),
    image.exponent, image.exponentAligned,
    fun p h => (ran.keepsSharedRead owner layout (exp p h)).trans (image.exponentRead p h), ?_⟩
  let addr := (PointEncode.RISCV64.exponentRegion (encodeBase base)).base
  have word (k : Nat) (h : k ≤ 24) :
      out.mem.read64 (addr + BitVec.ofNat 64 k) = s.mem.read64 (addr + BitVec.ofNat 64 k) := by
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ran.keepsShared owner layout.sharedSeparate (exp _
      (caller_region_contains_offset _ image.exponent.noWrap (k + j.val) (by change k + j.val < 32; have := j.isLt; omega)))
  have val : memoryWords out addr = memoryWords s addr := by
    unfold memoryWords
    rw [show out.mem.read64 addr = s.mem.read64 addr by simpa only [BitVec.add_zero] using word 0 (by decide),
      show out.mem.read64 (addr + 8) = s.mem.read64 (addr + 8) from word 8 (by decide),
      show out.mem.read64 (addr + 16) = s.mem.read64 (addr + 16) from word 16 (by decide),
      show out.mem.read64 (addr + 24) = s.mem.read64 (addr + 24) from word 24 (by decide)]
  exact (congrArg (fun x => x.bytes) val).trans image.literal

open Crypto.SHA512OneShot (memoryView)

def ExpandText.advance {base root : _} {env : Environment (scope base root)} {tick m s events next out}
    (image : ExpandText base s)
    (ran : Run env tick m s events next out) (owner : Owned (base := base) (root := root) events)
    (layout : Layout base root) : ExpandText base out := by
  have text (p : Addr) (h : (expandText base).Contains p) : (scope base root).shared p :=
    .inr (.inr (.inr (.inl h)))
  have sha (p : Addr) (h : (hashClosure base).Contains p) : (scope base root).shared p :=
    .inr (.inr (.inr (.inr (.inl h))))
  have executable (p : Addr) (before : s.mem.canExec p 1 = true) (held : (scope base root).shared p) :
      out.mem.canExec p 1 = true := by
    simpa only [Arm64.Memory.canExec, Arm64.Memory.allPerm, Bool.and_true, ran.keepsPermissions (.inl held)]
      using before
  refine ⟨?_, ?_, image.shaRAM, fun p h => (ran.keepsSharedRead owner layout (text p h)).trans (image.readText p h),
    fun p h => executable p (image.executeText p h) (text p h),
    fun p h => (ran.keepsSharedRead owner layout (sha p h)).trans (image.readSHA p h),
    fun p h => executable p (image.executeSHA p h) (sha p h)⟩
  · refine ⟨?_, image.wrapper.ram, ?_, image.wrapper.length⟩
    · intro i bound
      let p := expandBase base + BitVec.ofNat 64 i
      have region : (expandText base).Contains p := caller_region_contains_offset
        (expandText base) image.wrapper.ram.noWrap i (Nat.lt_of_lt_of_le bound image.wrapper.length)
      have val := ran.keepsSharedByte owner layout (text p region)
      exact (congrArg UInt8.ofBitVec val).trans (image.wrapper.loaded i bound)
    · apply (Crypto.ARM64.Imported.allPerm_true_iff ..).mpr
      intro i fit
      let p := expandBase base + BitVec.ofNat 64 i
      have region : (expandMemory base out).text.Contains p := caller_region_contains_offset
        (expandText base) image.wrapper.ram.noWrap i fit
      change ((memoryView (expandMemory base out).policy out.mem).perm p).x = true
      rw [(expandMemory base out).viewPerm]
      unfold Expand.Memory.policy
      rw [if_pos (Or.inl region)]
      rfl
  · apply Expand.RISCV64.sameSHAImage image.sha
    intro i fit
    let p := (hashClosure base).base + BitVec.ofNat 64 i
    have region : (hashClosure base).Contains p :=
      caller_region_contains_offset (hashClosure base) image.shaRAM.noWrap i fit
    have policy (u : CPU) : (expandMemory base u).policy p = some .rx := by
      unfold Expand.Memory.policy
      rw [if_pos (Or.inr (show (expandMemory base u).shaText.Contains p from region))]
    change some ((expandMemory base out).policy p, out.mem.read8 p) =
      some ((expandMemory base s).policy p, s.mem.read8 p)
    rw [policy out, policy s, ran.keepsSharedByte owner layout (sha p region)]

end Crypto.Ed25519.PublicKey.RISCV64.Qualified
