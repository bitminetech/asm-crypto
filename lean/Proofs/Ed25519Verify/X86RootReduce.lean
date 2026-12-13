import Proofs.Ed25519Verify.X86RootHash
import Proofs.Ed25519Verify.X86RootMultiply

namespace Crypto.Ed25519.Verify.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView_read)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (savedBase)
open Crypto.Keccak256 (byteLength)
open Crypto.Ed25519.ScalarReduce.X86_64 (Text blockAt inputAt inputRegion outputRegion)
open EthLib.Base.ByteOrder (ofLE toLE)
open Native (Replay)

theorem EntryInput.reduceTarget {profile base scope root} (c : EntryInput profile base scope root) :
    canonical (Stage.reduce.address base) = true := by
  apply c.frameInput.canonical
  have h := (c.reduce.code .entry).fetch 0 (by decide +kernel)
  simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using h

def EntryInput.reduceStage {profile base scope root s seen} (c : EntryInput profile base scope root)
    (cursor : Cursor base root scope seen s Stage.reduce.start) :
    ReductionStage base scope root s (Stage.reduce.entry s) c.physical := by
  have path := c.dispatch Stage.reduce cursor.replay cursor.regs.stack cursor.pc cursor.live c.reduceTarget
  exact ⟨c.frameInput, path.2, cursor.regs.stack, c.canonicalContinuation .reduce,
    transferReduce c.reduce (cursor.replay.append path.1) c.frameInput.separate⟩

theorem reduction_block (s : Cpu) (p : Val) : blockAt s.mem p = fieldAt s p :=
  scalarAt_fieldAt s p

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
attribute [local irreducible] Stage.entry hashDigest fieldAt in
theorem digest_to_reduce {profile base scope root s seen} (c : EntryInput profile base scope root)
    (cursor : Cursor base root scope seen s Stage.reduce.start)
    (digest : ∀ i : Fin 64, s.mem.read (s.regs.get .rsp + 384#64 + BitVec.ofNat 64 i.val) =
      (hashDigest c)[i.val].toBitVec) :
    inputAt (Stage.reduce.entry s) = hashDigest c := by
  let t := Stage.reduce.entry s
  have args : t.regs.get .rdi = s.regs.get .rsp + 384#64 := congrArg Prod.fst (c.reduceStage cursor).call.args
  have mem (i : Fin 64) :
      t.mem.read (s.regs.get .rsp + 384#64 + BitVec.ofNat 64 i.val) = (hashDigest c)[i.val].toBitVec := by
    rw [c.childFrame .reduce cursor rfl c.reduceTarget]
    · exact digest i
    · intro hit
      have here := c.frameOffset 1176 616 (384 + i.val : Nat) (by decide) (by have := i.isLt; omega)
      have location : ((s.regs.get .rsp + 384#64 + BitVec.ofNat 64 i.val)) =
          root.regs.get .rsp - 664#64 + BitVec.ofNat 64 (384 + i.val : Nat) := by
        rw [cursor.regs.stack, BitVec.ofNat_add, BitVec.add_assoc]
      have inside : (regionSlice (frame root) 1176 616).Contains
          (s.regs.get .rsp + 384#64 + BitVec.ofNat 64 i.val) := by
        have eq : (regionSlice (frame root) 1176 616).base = root.regs.get .rsp - 664#64 := by
          exact congrArg Region.base (Crypto.HMACSHA256.stackRegion_slice _
            1840 1176 616 (by decide))
        rw [location, ← eq]
        exact Crypto.ARM64.Imported.caller_region_contains_offset _
          (regionSlice_valid _ _ _ c.frameValid (by change _ ≤ 1840; decide)) _
          (by change 384 + i.val < 616; have := i.isLt; omega)
      exact regionSlices_disjoint _ 1168 8 1176 616 c.frameValid (by decide)
        (by change _ ≤ 1840; decide) _ ⟨hit, inside⟩
  unfold inputAt
  show blockAt t.mem (t.regs.get .rdi) ++ blockAt t.mem (t.regs.get .rdi + 32#64) = hashDigest c
  rw [args, reduction_block t, reduction_block t]
  apply Vector.ext
  intro i fit
  by_cases low : i < 32
  · rw [Vector.getElem_append_left low]
    apply UInt8.eq_of_toBitVec_eq
    exact (field_byte t _ ⟨i, low⟩).trans (mem ⟨i, fit⟩)
  · rw [Vector.getElem_append_right fit (by omega : 32 ≤ i)]
    apply UInt8.eq_of_toBitVec_eq
    rw [field_byte t _ ⟨i-32, by omega⟩]
    have eq : s.regs.get .rsp + 384#64 + 32#64 + BitVec.ofNat 64 (i-32) =
        s.regs.get .rsp + 384#64 + BitVec.ofNat 64 i := by
      rw [BitVec.add_assoc (s.regs.get .rsp + 384#64), ← show BitVec.ofNat 64 32 = 32#64 from rfl,
        ← BitVec.ofNat_add, Nat.add_sub_of_le (by omega : 32 ≤ i)]
    rw [eq]
    exact mem ⟨i, fit⟩

def reducedDigest {profile base scope root} (c : EntryInput profile base scope root) :=
  Crypto.Ed25519.ScalarReduce.reference (hashDigest c)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
attribute [local irreducible] Stage.entry hashDigest fieldAt in
theorem EntryInput.reduceCursor {profile base scope root other s t seen}
    (a : EntryInput profile base scope root) (b : EntryInput profile base scope other)
    (l : Cursor base root scope seen s Stage.reduce.start) (r : Cursor base other scope seen t Stage.reduce.start)
    (lDigest : ∀ i : Fin 64, s.mem.read (s.regs.get .rsp + 384#64 + BitVec.ofNat 64 i.val) = (hashDigest a)[i.val].toBitVec)
    (rDigest : ∀ i : Fin 64, t.mem.read (t.regs.get .rsp + 384#64 + BitVec.ofNat 64 i.val) = (hashDigest b)[i.val].toBitVec)
    (sp : root.regs.get .rsp = other.regs.get .rsp) :
    ∃ s' t' next, Cursor base root scope (seen ++ next) s' Stage.baseMul.start ∧
      Cursor base other scope (seen ++ next) t' Stage.baseMul.start ∧
      next.length = 3 + Crypto.Ed25519.ScalarReduce.X86_64.code.length +
        3 * ScalarMul.X86_64.code.length + ScalarAdd.X86_64.code.length ∧
      fieldAt s' (s'.regs.get .rsp + 448#64) = reducedDigest a ∧
      fieldAt t' (t'.regs.get .rsp + 448#64) = reducedDigest b ∧
      KeepsSlice s s' (regionSlice (frame root) 1176 128) ∧
      KeepsSlice t t' (regionSlice (frame other) 1176 128) := by
  have same := l.regs.stack.trans (sp ▸ r.regs.stack.symm)
  obtain ⟨s', t', events, ranL, ranR, fuel, resL, resR⟩ :=
    reduction_pair (a.reduceStage l) (b.reduceStage r) same
  have consume {root before out} (c : EntryInput profile base scope root)
      (cursor : Cursor base root scope seen before Stage.reduce.start)
      (bytes : ∀ i : Fin 64, before.mem.read (before.regs.get .rsp + 384#64 + BitVec.ofNat 64 i.val) =
        (hashDigest c)[i.val].toBitVec)
      (path : Crypto.Ed25519.Sign.X86_64.Replay scope (Stage.reduce.entry before) events out)
      (res : ReduceCompleted (c.reduceStage cursor) out) :
      Cursor base root scope (seen ++ (Stage.reduce.trace base (before.regs.get .rsp) ++ events)) out Stage.baseMul.start ∧
      fieldAt out (out.regs.get .rsp + 448#64) = reducedDigest c ∧
      KeepsSlice before out (regionSlice (frame root) 1176 128) := by
    have localEffects := c.returnedChild cursor c.reduceTarget path res.pc res.result.live res.stack res.saved
      928 240 1624 32 (by decide) (by decide) res.frame
    refine ⟨localEffects.1, ?_, ?_⟩
    · have geom := reductionRegions (c.reduceStage cursor).call cursor.regs.stack
      have address : (regionSlice (frame root) 1624 32).base = out.regs.get .rsp + 448#64 := by
        rw [res.stack]
        exact congrArg Region.base (cursor.regs.regionAt 448 32)
      have h := res.result.bytes
      change blockAt out.mem (outputRegion (Stage.reduce.entry before)).base =
        Crypto.Ed25519.ScalarReduce.reference (inputAt (Stage.reduce.entry before)) at h
      rw [geom.2.2.2, address, reduction_block, digest_to_reduce c cursor bytes] at h
      exact h
    · intro p here
      exact localEffects.2 p
        (fun h => regionSlices_disjoint _ 1168 8 1176 128 c.frameValid (by decide)
          (by change _ ≤ 1840; decide) p ⟨h, here⟩)
        (fun h => regionSlices_disjoint _ 928 240 1176 128 c.frameValid (by decide)
          (by change _ ≤ 1840; decide) p ⟨h, here⟩)
        (fun h => regionSlices_disjoint _ 1176 128 1624 32 c.frameValid (by decide)
          (by change _ ≤ 1840; decide) p ⟨here, h⟩)
  have one := consume a l lDigest ranL resL
  have two := consume b r rDigest ranR resR
  rw [← same] at two
  refine ⟨s', t', _, one.1, two.1, ?_, one.2.1, two.2.1, one.2.2, two.2.2⟩
  rw [List.length_append, fuel, show (Stage.reduce.trace base (s.regs.get .rsp)).length = 3 from rfl]
  omega

#print axioms EntryInput.reduceCursor

end Crypto.Ed25519.Verify.X86_64
