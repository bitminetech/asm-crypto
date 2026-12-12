import Proofs.Ed25519Sign.RISCV64Dispatch

namespace Crypto.Ed25519.Sign.RISCV64

open Crypto.RISCV64 (Addr Access CPU memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline
open Crypto.Ed25519.FePow.RISCV64 (ByteArea)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText)
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Environment Run)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell allPerm_true_iff)
open Crypto.Keccak256 (byteLength)

abbrev signatureRegion (root : CPU) : Region := ⟨root.reg 12#5, 64⟩

def Owned (scope : BorrowScope) (events : List (List Access)) : Prop :=
  ∀ e ∈ events, ∀ access ∈ e, CallAccess scope (memoryEvent access)

theorem Owned.append {scope left right} (a : Owned scope left) (b : Owned scope right) :
    Owned scope (left ++ right) :=
  fun e seen access h => (List.mem_append.mp seen).elim (fun found => a e found access h)
    (fun found => b e found access h)

theorem advanceArea {scope} {env : Environment scope} {tick m s events next out addr n}
    (ran : Run env tick m s events next out) (area : ByteArea s addr n)
    (held : ∀ p, (⟨addr, n⟩ : Region).Contains p → scope.protected p) :
    ByteArea out addr n := by
  refine ⟨area.ram, area.aligned, ?_, ?_⟩
  · intro i bound
    exact ran.keepsReadable (held _ (caller_region_contains_offset (⟨addr, n⟩ : Region) area.ram.noWrap i bound)) (area.read i bound)
  · intro i bound
    have keep := ran.keepsPermissions (held _ (caller_region_contains_offset (⟨addr, n⟩ : Region) area.ram.noWrap i bound))
    simpa only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, BitVec.add_zero, Bool.and_true, keep]
      using area.write i bound

def advanceText {scope} {env : Environment scope} {tick m s events next out image addr n}
    (ran : Run env tick m s events next out) (owned : Owned scope events)
    (apart : ∀ p, scope.shared p → ¬scope.exclusive p)
    (text : CallerText image addr n s)
    (held : ∀ p, (⟨addr, n⟩ : Region).Contains p → scope.shared p) :
    CallerText image addr n out := by
  refine ⟨?_, text.ram, ?_, text.length⟩
  · intro i fit
    have p := held _ (caller_region_contains_offset (⟨addr, n⟩ : Region) text.ram.noWrap i
      (Nat.lt_of_lt_of_le fit text.length))
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (ran.keepsShared owned apart p))).trans (text.loaded i fit)
  · apply (allPerm_true_iff ..).mpr
    intro i fit
    have p := held _ (caller_region_contains_offset (⟨addr, n⟩ : Region) text.ram.noWrap i fit)
    rw [ran.keepsPermissions (.inl p)]
    exact (allPerm_true_iff ..).mp text.exec i fit

structure RootLayout (base : Addr) (root : CPU) (scope : BorrowScope) : Prop where
  wrapper : LocalInput root root base scope
  expand : ExpandLayout base root scope
  codeShared : ∀ p, (⟨base, extent⟩ : Region).Contains p → scope.shared p
  signatureApart : (signatureRegion root).Disjoint (rootFrame root)
  frameWrites : ∀ p, scope.exclusive p → (rootFrame root).Contains p ∨ (signatureRegion root).Contains p

def RootLayout.advance {base scope root out}
    (layout : RootLayout base root scope) {env : Environment scope} {tick m events next}
    (run : Run env tick m root events next out) (owned : Owned scope events) :
    LocalInput root out base scope := by
  have apart : ∀ p, scope.shared p → ¬scope.exclusive p := layout.expand.separate
  have text := advanceText run owned apart
    (show CallerText (image ++ [fetchSuffix]) base extent root from
      ⟨layout.wrapper.bytes, layout.wrapper.layout, layout.wrapper.executable, by decide +kernel⟩)
    layout.codeShared
  exact ⟨text.ram, text.loaded, text.exec, layout.wrapper.codeOwned,
    advanceArea run layout.wrapper.stack (fun p pIn => .inr (layout.wrapper.frameOwned p pIn)),
    layout.wrapper.frameOwned,
    advanceArea run layout.wrapper.signature (fun p pIn => .inr (layout.wrapper.signatureOwned p pIn)),
    layout.wrapper.signatureOwned⟩

theorem stageEven {base : Addr} {s : CPU} (aligned : base.toNat % 8 = 0)
    {offset : Nat} (pc : s.pc = base + BitVec.ofNat 64 offset) (even : offset % 2 = 0) :
    s.pc.toNat % 2 = 0 := by
  rw [pc]
  exact evenAddress base aligned offset even

end Crypto.Ed25519.Sign.RISCV64
