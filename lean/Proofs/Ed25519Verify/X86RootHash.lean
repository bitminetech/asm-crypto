import Proofs.Ed25519Verify.X86Prefix
import Proofs.Ed25519Verify.X86ChildFrame

namespace Crypto.Ed25519.Verify.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (savedBase)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Ed25519.Sign.X86_64.Digest (rootImage)
open Native (Replay vectorRun vectorTrace)

theorem EntryInput.hashTarget {profile base scope root} (c : EntryInput profile base scope root) :
    canonical (Stage.hash.address base) = true := by
  apply c.frameInput.canonical
  have held := c.hash.wrapper.fetch 0 (by cases profile <;> decide +kernel)
  simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using held

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
attribute [local irreducible] hashPrefix in
def EntryInput.hashStage {profile base scope root s seen} (c : EntryInput profile base scope root)
    (cursor : Cursor base root scope seen s Stage.hash.start)
    (prefixData : ∀ i : Fin 64, s.mem.read (s.regs.get .rsp + 480#64 + BitVec.ofNat 64 i.val) =
      (hashPrefix root)[i.val]!.toBitVec) :
    HashStage profile base scope root s (Stage.hash.entry s) c.physical := by
  have dispatch := c.dispatch Stage.hash cursor.replay cursor.regs.stack cursor.pc cursor.live c.hashTarget
  have call := dispatch.2
  have path := cursor.replay.append dispatch.1
  refine ⟨c.frameInput, call, cursor.regs.stack, c.canonicalContinuation .hash,
    transferHash c.hash path c.frameInput.separate, c.message, c.extent, ?_, hashPrefix root,
    hashPrefix_size root, ?_, ?_⟩
  · rw [cursor.regs.descriptor]
    exact transferMessage c.msg path c.frameInput.separate
  · intro i
    have ptr : (Stage.hash.entry s).regs.get .rdi = s.regs.get .rsp + 480#64 := congrArg Prod.fst call.args
    rw [ptr]
    let j : Fin 64 := ⟨i.val, (hashPrefix_size root) ▸ i.isLt⟩
    have valid := c.vectorMembership .prefix j.val j.isLt
    have p : s.regs.get .rsp + 480#64 + BitVec.ofNat 64 j.val =
        root.regs.get .rsp - 664#64 + BitVec.ofNat 64 (480+j.val) := by
      rw [cursor.regs.stack, BitVec.ofNat_add, BitVec.add_assoc]
    have stable : ¬(regionSlice (frame root) 1168 8).Contains
        (root.regs.get .rsp - 664#64 + BitVec.ofNat 64 (480+j.val)) :=
      fun hit => regionSlices_disjoint _ 1168 8 1656 64 c.frameValid (by decide)
        (by change _ ≤ 1840; decide) _ ⟨hit, valid⟩
    change (Stage.hash.entry s).mem.read (s.regs.get .rsp + 480#64 + BitVec.ofNat 64 j.val) = _
    rw [p, c.childFrame .hash cursor rfl c.hashTarget _ stable, ← p]
    exact prefixData j
  · rw [hashPrefix_size root]; exact c.total

theorem EntryInput.prefixCursor {profile base scope root s seen} (c : EntryInput profile base scope root)
    (cursor : Cursor base root scope seen s VectorBlock.prefix.offset) :
    let t := vectorRun VectorBlock.prefix.code s
    Cursor base root scope (seen ++ vectorTrace VectorBlock.prefix.code s.rip s.regs) t Stage.hash.start ∧
    ∀ i : Fin 64, t.mem.read (t.regs.get .rsp + 480#64 + BitVec.ofNat 64 i.val) =
      (hashPrefix root)[i.val]!.toBitVec := by
  have path := (c.runVector .prefix cursor).1
  have sp := (Native.vectorRun_effect VectorBlock.prefix.code s).2.1
  refine ⟨path, ?_⟩
  intro i
  rw [sp]
  exact c.prefixBytes cursor i

def hashDigest {profile base scope root} (c : EntryInput profile base scope root) : Vector UInt8 64 :=
  (Crypto.Reference.Ed25519HashRFC.reference (hashPrefix root) c.message.bytes).2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
attribute [local irreducible] hashPrefix in
theorem EntryInput.hashCursor {profile base scope root other s t seen}
    (a : EntryInput profile base scope root) (b : EntryInput profile base scope other)
    (l : Cursor base root scope seen s Stage.hash.start) (r : Cursor base other scope seen t Stage.hash.start)
    (lPref : ∀ i : Fin 64, s.mem.read (s.regs.get .rsp + 480#64 + BitVec.ofNat 64 i.val) =
      (hashPrefix root)[i.val]!.toBitVec)
    (rPref : ∀ i : Fin 64, t.mem.read (t.regs.get .rsp + 480#64 + BitVec.ofNat 64 i.val) =
      (hashPrefix other)[i.val]!.toBitVec)
    (sp : root.regs.get .rsp = other.regs.get .rsp) (desc : root.regs.get .rsi = other.regs.get .rsi)
    (offset : a.message.offset = b.message.offset) (len : a.message.bytes.size = b.message.bytes.size) :
    ∃ s' t' next, Cursor base root scope (seen ++ next) s' Stage.reduce.start ∧
      Cursor base other scope (seen ++ next) t' Stage.reduce.start ∧
      next.length ≤ 13000 * a.message.bytes.size + 930005 ∧
      (∀ i : Fin 64, s'.mem.read (s'.regs.get .rsp + 384#64 + BitVec.ofNat 64 i.val) = (hashDigest a)[i.val].toBitVec) ∧
      (∀ i : Fin 64, t'.mem.read (t'.regs.get .rsp + 384#64 + BitVec.ofNat 64 i.val) = (hashDigest b)[i.val].toBitVec) ∧
      KeepsSlice s s' (regionSlice (frame root) 1176 128) ∧
      KeepsSlice t t' (regionSlice (frame other) 1176 128) := by
  have ls := l.regs.stack.trans (sp ▸ r.regs.stack.symm)
  have ds := l.regs.descriptor.trans (desc ▸ r.regs.descriptor.symm)
  obtain ⟨lhs, _⟩ := a.dispatch .hash l.replay l.regs.stack l.pc l.live a.hashTarget
  obtain ⟨rhs, _⟩ := b.dispatch .hash r.replay r.regs.stack r.pc r.live b.hashTarget
  obtain ⟨s', t', events, hhL, hhR, cost, resultA, resultB⟩ :=
    hash_pair (a.hashStage l lPref) (b.hashStage r rPref) ls ds offset len
  let head := Stage.hash.trace base (s.regs.get .rsp)
  have hR : Replay scope t head (Stage.hash.entry t) := by unfold head; rw [ls]; exact rhs
  have combine {root s seen out} (c : EntryInput profile base scope root)
      (cursor : Cursor base root scope seen s Stage.hash.start) (run : Replay scope s head (Stage.hash.entry s))
      (pref : ∀ i : Fin 64, s.mem.read (s.regs.get .rsp + 480#64 + BitVec.ofNat 64 i.val) = (hashPrefix root)[i.val]!.toBitVec)
      (path : Crypto.Ed25519.Sign.X86_64.Replay scope (Stage.hash.entry s) events out)
      (done : HashCompleted (c.hashStage cursor pref) out) :
      Cursor base root scope (seen ++ (head ++ events)) out Stage.reduce.start ∧
        KeepsSlice s out (regionSlice (frame root) 1176 128) := by
    have localEffects := c.returnedChild cursor c.hashTarget path done.pc done.live done.stack done.saved
      64 1104 1560 64 (by decide) (by decide) done.frame
    refine ⟨cursor.advance (run.append (Replay.ofSign path)) done.pc done.live done.stack done.saved ?_, ?_⟩
    · intro j fit
      exact localEffects.2 _ (c.savedOutside (off := 1168) (len := 8) (by decide) j fit)
        (c.savedOutside (off := 64) (len := 1104) (by decide) j fit)
        (c.savedOutside (off := 1560) (len := 64) (by decide) j fit)
    · intro p here
      exact localEffects.2 p
        (fun h => regionSlices_disjoint _ 1168 8 1176 128 c.frameValid (by decide)
          (by change _ ≤ 1840; decide) p ⟨h, here⟩)
        (fun h => regionSlices_disjoint _ 64 1104 1176 128 c.frameValid (by decide)
          (by change _ ≤ 1840; decide) p ⟨h, here⟩)
        (fun h => regionSlices_disjoint _ 1176 128 1560 64 c.frameValid (by decide)
          (by change _ ≤ 1840; decide) p ⟨here, h⟩)
  have one := combine a l lhs lPref hhL resultA
  have two := combine b r hR rPref hhR resultB
  refine ⟨s', t', head ++ events, one.1, two.1, ?_, ?_, ?_, one.2, two.2⟩
  · rw [List.length_append, show head.length = 5 by rfl]
    change events.length ≤ 13000 * a.message.bytes.size + 930000 at cost
    omega
  · intro i
    rw [resultA.stack]
    exact resultA.digest i
  · intro i
    rw [resultB.stack]
    exact resultB.digest i

#print axioms EntryInput.hashCursor

end Crypto.Ed25519.Verify.X86_64
