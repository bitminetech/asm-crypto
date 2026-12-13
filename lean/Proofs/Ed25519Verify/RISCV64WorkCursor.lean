import Proofs.Ed25519Verify.RISCV64EntryResources
import Proofs.Ed25519Verify.RISCV64ScalarPublic

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText)
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Contained Environment)
open Crypto.ARM64.Imported (caller_region_contains_offset)

theorem Progress.embed {inner outer env tick m root events next s}
    (h : Contained inner outer) (run : Progress inner (h.environment env 0) tick m root events next s) :
    Progress outer env tick m root events next s :=
  ⟨by simpa only [Nat.zero_add] using h.embed env 0 run.ran, run.state, run.system,
    fun e he a ha => h.access (run.access e he a ha)⟩

theorem Progress.kept {scope env tick m root events next s}
    (run : Progress scope env tick m root events next s) {p : Addr}
    (held : scope.protected p) (fixed : ¬scope.exclusive p) :
    s.mem.cells p = root.mem.cells p :=
  run.ran.keepsCell held (fun e he a ha writing => fixed ((run.access e he a ha).2.1 p writing))

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000


theorem EntryInput.holdsWorkText {base scope root text} (q : EntryInput base scope root text) :
    ∀ i < Crypto.Ed25519.Verify.RISCV64.extent, (workScope root scope).protected (base + BitVec.ofNat 64 i) :=
  fun i hi => q.holdsText _ (q.key.caller.wrapper _ (caller_region_contains_offset (rootText base) q.key.caller.image.ram.noWrap i hi))

structure WorkCursor {base : Addr} {ambient : BorrowScope} {root : CPU} {text : Region}
    (q : EntryInput base ambient root text)
    (env : Environment (workScope root ambient)) (tick : Nat) (m : Machine) (begin : CPU)
    (events : List (List Access)) (next : Machine) (s : CPU) where
  run : Progress (workScope root ambient) env tick m begin events next s
  locals : Locals root s
  platform : KeepsPlatform root s
  stack : RootStack root s
  wrapper : CallerText image base extent s
  fixed : ∀ p, ambient.protected p → ¬(rootFrame root).Contains p →
    ¬(flagArea root).Contains p → s.mem.cells p = root.mem.cells p

theorem WorkCursor.advance {base ambient root text} {q : EntryInput base ambient root text}
    {env tick m begin events next s down out tail}
    (c : WorkCursor q env tick m begin events next s)
    (run : Progress (workScope root ambient) env (tick + events.length) next s tail down out)
    (local' : Locals root out) (platform : KeepsPlatform s out) :
    WorkCursor q env tick m begin (events ++ tail) down out := by
  have wrapper (i : Nat) (hi : i < extent) :=
    q.key.caller.wrapper _ (caller_region_contains_offset (rootText base) c.wrapper.ram.noWrap i hi)
  refine ⟨c.run.append run, local', fun r hr => (platform r hr).trans (c.platform r hr),
    c.stack.advance run q.holdsWork, text_after run c.wrapper (fun i hi => q.holdsText _ (wrapper i hi))
      (fun i hi => q.readCode _ (wrapper i hi)), ?_⟩
  intro p held stack flag
  exact (run.kept (.inl held) (fun h => ((workContained q.key.caller).2 p h).elim stack flag)).trans
    (c.fixed p held stack flag)

theorem WorkCursor.read {base ambient root text} {q : EntryInput base ambient root text}
    {env tick m begin events next s}
    (c : WorkCursor q env tick m begin events next s) {r : Region}
    (loaded : ReadArea ambient root r) (stack : (rootFrame root).Disjoint r)
    (flag : (flagArea root).Disjoint r) :
    ReadArea (workScope root ambient) s r := by
  refine ⟨loaded.ram, fun p hp => .inl (loaded.holds p hp), ?_⟩
  intro p hp
  have eq := c.fixed p (loaded.holds p hp) (fun h => stack p ⟨h,hp⟩) (fun h => flag p ⟨h,hp⟩)
  rw [Crypto.ARM64.Imported.canRead_cells_eq _ _ _ _ (fun i hi => by
    have zero : i = 0 := by omega
    simpa only [zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using eq)]
  exact loaded.read p hp

theorem WorkCursor.keepsWord {base ambient root text} {q : EntryInput base ambient root text}
    {env tick m begin events next s}
    (c : WorkCursor q env tick m begin events next s) {r : Region}
    (loaded : ReadArea ambient root r) (stack : (rootFrame root).Disjoint r)
    (flag : (flagArea root).Disjoint r) (off : Nat) (fit : off + 8 ≤ r.bytes) :
    s.mem.read64 (r.base + BitVec.ofNat 64 off) = root.mem.read64 (r.base + BitVec.ofNat 64 off) := by
  apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
  intro i
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have here := caller_region_contains_offset r loaded.ram.noWrap (off + i.val) (by have := i.isLt; omega)
  exact c.fixed _ (loaded.holds _ here) (fun h => stack _ ⟨h, here⟩) (fun h => flag _ ⟨h, here⟩)

theorem WorkCursor.keepsField {base ambient root text} {q : EntryInput base ambient root text}
    {env tick m begin events next s}
    (c : WorkCursor q env tick m begin events next s) {r : Region}
    (loaded : ReadArea ambient root r) (stack : (rootFrame root).Disjoint r)
    (flag : (flagArea root).Disjoint r) (off : Nat) (fit : off + 32 ≤ r.bytes) :
    Crypto.Ed25519.FePow.RISCV64.fieldAt s (r.base + BitVec.ofNat 64 off) =
      Crypto.Ed25519.FePow.RISCV64.fieldAt root (r.base + BitVec.ofNat 64 off) := by
  apply Crypto.Ed25519.PointEncode.RISCV64.heldField (region := Crypto.HMACSHA256.regionSlice r off 32)
    (loaded.ram.offset fit (by decide : 0 < 32)).noWrap rfl
  intro p hp
  have here := Crypto.HMACSHA256.regionSlice_inside r off 32 loaded.ram.noWrap fit p hp
  exact c.fixed p (loaded.holds p here) (fun h => stack p ⟨h, here⟩) (fun h => flag p ⟨h, here⟩)

theorem WorkCursor.code {base ambient root text} {q : EntryInput base ambient root text}
    {env tick m begin events next s}
    (c : WorkCursor q env tick m begin events next s) {addr bytes im}
    (loaded : CallerText im addr bytes root)
    (inside : ∀ p, (⟨addr, bytes⟩ : Region).Contains p → text.Contains p) :
    CallerText im addr bytes s := by
  have place (i : Nat) (hi : i < bytes) :=
    inside _ (caller_region_contains_offset ⟨addr, bytes⟩ loaded.ram.noWrap i hi)
  have same (i : Nat) (hi : i < bytes) := c.fixed _ (q.key.caller.holds _ (place i hi))
    (fun h => q.key.caller.codeApart _ ⟨h, place i hi⟩) (fun h => q.key.flagText _ ⟨h, place i hi⟩)
  refine ⟨?_, loaded.ram, ?_, loaded.length⟩
  · intro i hi
    exact (congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _
      (same i (lt_of_lt_of_le hi loaded.length)))).trans (loaded.loaded i hi)
  · exact (Crypto.ARM64.Imported.canExec_cells_eq _ _ _ _ same).trans loaded.exec

end Crypto.Ed25519.Verify.RISCV64
