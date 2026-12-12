import Proofs.Ed25519Sign.X86RootEncode
import Proofs.Ed25519Sign.X86RootProduct
import Proofs.Ed25519Sign.X86RootSum
import Proofs.Ed25519Sign.X86RootReturn
import Proofs.Ed25519Sign.ReferenceBridge

namespace Crypto.Ed25519.Sign.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView_read)
open Crypto.Reference.Ed25519SignRFC (encodeMultiple)
open Crypto.Ed25519.ScalarReduce.X86_64 (blockAt)
open EthLib.Base.ByteOrder (ofLE)

structure PubliclyAgrees {profile base scope s t}
    (a : RootInput profile base scope s) (b : RootInput profile base scope t) : Prop where
  stack : s.regs.get .rsp = t.regs.get .rsp
  seed : s.regs.get .rdi = t.regs.get .rdi
  message : s.regs.get .rsi = t.regs.get .rsi
  signature : s.regs.get .rdx = t.regs.get .rdx
  offset : a.message.offset = b.message.offset
  count : a.message.bytes.size = b.message.bytes.size

abbrev scalar {profile base scope s} (a : RootInput profile base scope s) :=
  (Crypto.Reference.Ed25519ExpandRFC.reference a.seed).1

abbrev noncePrefix {profile base scope s} (a : RootInput profile base scope s) :=
  (Crypto.Reference.Ed25519ExpandRFC.reference a.seed).2

abbrev publicKey {profile base scope s} (a : RootInput profile base scope s) := encodeMultiple (scalar a)

abbrev nonceDigest {profile base scope s} (a : RootInput profile base scope s) :=
  (Crypto.Reference.Ed25519HashRFC.reference ⟨(noncePrefix a).toArray⟩ a.message.bytes).2

abbrev reducedNonce {profile base scope s} (a : RootInput profile base scope s) :=
  Crypto.Ed25519.ScalarReduce.reference (nonceDigest a)

abbrev encodedNonce {profile base scope s} (a : RootInput profile base scope s) :=
  encodeMultiple (reducedNonce a)

abbrev challengeDigest {profile base scope s} (a : RootInput profile base scope s) :=
  (Crypto.Reference.Ed25519HashRFC.reference ⟨(encodedNonce a ++ publicKey a).toArray⟩ a.message.bytes).2

abbrev reducedChallenge {profile base scope s} (a : RootInput profile base scope s) :=
  Crypto.Ed25519.ScalarReduce.reference (challengeDigest a)

abbrev scaled {profile base scope s} (a : RootInput profile base scope s) :=
  Crypto.Ed25519.ScalarMul.rfcMontgomery (scalar a) (reducedChallenge a)

abbrev unscaled {profile base scope s} (a : RootInput profile base scope s) :=
  Crypto.Ed25519.ScalarMul.rfcMontgomery (scaled a) montgomeryR2

abbrev rfcS {profile base scope s} (a : RootInput profile base scope s) :=
  Crypto.Ed25519.ScalarAdd.rfcAdd (reducedNonce a) (unscaled a)

structure PairPath (scope : BorrowScope) (s t u v : Cpu) (limit : Nat) where
  events : List Event
  left : Replay scope s events u
  right : Replay scope t events v
  bound : events.length ≤ limit

@[irreducible] def PairPath.append {scope s t u v w x n m} (front : PairPath scope s t u v n)
    (suffix : PairPath scope u v w x m) : PairPath scope s t w x (n + m) :=
  ⟨front.events ++ suffix.events, front.left.append suffix.left, front.right.append suffix.right,
    by simp only [List.length_append]; exact Nat.add_le_add front.bound suffix.bound⟩

@[irreducible] def PairPath.weaken {scope s t u v n m} (front : PairPath scope s t u v n) (h : n ≤ m) :
    PairPath scope s t u v m :=
  ⟨front.events, front.left, front.right, front.bound.trans h⟩

theorem localBlock_get {s : Cpu} {off : Nat} {bytes : Vector UInt8 32}
    (value : localBlock s off = bytes) (i : Fin 32) :
    s.mem.read (s.regs.get .rsp + BitVec.ofNat 64 off + BitVec.ofNat 64 i.val) = bytes[i.val].toBitVec := by
  have got := congrArg (fun v : Vector UInt8 32 => v[i.val].toBitVec) value
  simpa [localBlock, blockAt, Crypto.Ed25519.ScalarReduce.ARM64.blockAt, byteView_read] using got

theorem prefix_bytes {s : Cpu} {bytes : Vector UInt8 32}
    (value : localBlock s 32 = bytes) (i : Fin (ByteArray.mk bytes.toArray).size) :
    s.mem.read (s.regs.get .rsp + 32#64 + BitVec.ofNat 64 i.val) =
      (ByteArray.mk bytes.toArray)[i.val]!.toBitVec := by
  have fit : i.val < 32 := by simpa [ByteArray.size] using i.isLt
  rw [getElem!_pos (ByteArray.mk bytes.toArray) i.val i.isLt]
  exact localBlock_get value ⟨i.val, fit⟩

theorem challenge_bytes {s : Cpu} {r a : Vector UInt8 32}
    (nonce : localBlock s 64 = r) (pub : localBlock s 96 = a)
    (i : Fin (ByteArray.mk (r ++ a).toArray).size) :
    s.mem.read ((s.regs.get .rsp) + 64#64 + BitVec.ofNat 64 i.val) =
      (ByteArray.mk (r ++ a).toArray)[i.val]!.toBitVec := by
  have hi : i.val < 32 + 32 := by simpa only [ByteArray.size, Vector.size_toArray] using i.isLt
  rw [getElem!_pos (ByteArray.mk (r ++ a).toArray) i.val i.isLt]
  change s.mem.read ((s.regs.get .rsp) + 64#64 + BitVec.ofNat 64 i.val) = ((r ++ a)[i.val]'hi).toBitVec
  by_cases lo : i.val < 32
  · rw [Vector.getElem_append_left lo]
    exact localBlock_get nonce ⟨i.val, lo⟩
  · have high : 32 ≤ i.val := by omega
    have fit : i.val - 32 < 32 := by omega
    rw [Vector.getElem_append_right hi high]
    have add : (s.regs.get .rsp) + BitVec.ofNat 64 96 + BitVec.ofNat 64 (i.val - 32) =
        (s.regs.get .rsp) + 64#64 + BitVec.ofNat 64 i.val := by
      calc
        _ = ((s.regs.get .rsp) + 64#64 + 32#64) + BitVec.ofNat 64 (i.val - 32) := by rw [show BitVec.ofNat 64 96 = 64#64 + 32#64 from rfl, ← BitVec.add_assoc]
        _ = _ := by rw [BitVec.add_assoc ((s.regs.get .rsp) + 64#64), ← show BitVec.ofNat 64 32 = 32#64 from rfl,
          ← BitVec.ofNat_add, show 32 + (i.val - 32) = i.val by omega]
    simpa only [add] using localBlock_get pub ⟨i.val - 32, fit⟩


theorem reduced_bound (digest : Vector UInt8 64) :
    ofLE (Crypto.Ed25519.ScalarReduce.reference digest) < Crypto.Ed25519.ScalarAdd.order := by
  rw [reduced_hash]
  exact Nat.mod_lt _ order_positive

theorem product_bound (a b : Vector UInt8 32) :
    ofLE (Crypto.Ed25519.ScalarMul.rfcMontgomery a b) < Crypto.Ed25519.ScalarAdd.order := by
  rw [Crypto.Ed25519.ScalarMul.rfcMontgomery_value]
  exact Crypto.Ed25519.ScalarReduce.montgomeryBound _ _

set_option maxHeartbeats 4000000 in
theorem throughNonce {profile base scope s t}
    (a : RootInput profile base scope s) (b : RootInput profile base scope t)
    (same : PubliclyAgrees a b) :
    ∃ u v,
      Nonempty (PairPath scope s t u v (13000 * a.message.bytes.size + 25045 + 878696 +
        Crypto.Ed25519.PointEncode.X86_64.instructionBound + 3 + 930006 + 1000)) ∧
      Cursor base s u 129 ∧ Cursor base t v 129 ∧
      localBlock u 0 = scalar a ∧ localBlock v 0 = scalar b ∧
      localBlock u 96 = publicKey a ∧ localBlock v 96 = publicKey b ∧
      localBlock u 256 = reducedNonce a ∧ localBlock v 256 = reducedNonce b := by
  let e := a.toEntryInput
  let f := b.toEntryInput
  obtain ⟨ev₁, u₁, v₁, run₁a, run₁b, expA, expB, bound₁⟩ := expand_pair e f same.stack same.seed
  let p₁ : PairPath scope s t u₁ v₁ 25045 := ⟨ev₁, run₁a, run₁b, bound₁⟩
  have c₁a := Cursor.afterExpand e expA
  have c₁b := Cursor.afterExpand f expB
  have a₁ : localBlock u₁ 0 = scalar a := by
    apply blockAt_bytes
    intro i
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using expA.scalar i
  have b₁ : localBlock v₁ 0 = scalar b := by
    apply blockAt_bytes
    intro i
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using expB.scalar i
  have pref₁a : localBlock u₁ 32 = noncePrefix a := by
    apply blockAt_bytes
    intro i
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using expA.noncePrefix i
  have pref₁b : localBlock v₁ 32 = noncePrefix b := by
    apply blockAt_bytes
    intro i
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using expB.noncePrefix i
  obtain ⟨u₂, v₂, ev₂, run₂a, run₂b, bound₂, c₂a, c₂b, pointA, pointB, keep₂a, keep₂b⟩ :=
    Multiply.pairedStage a b .publicKey p₁.left p₁.right c₁a c₁b same.stack (scalar a) (scalar b) a₁ b₁
  let p₂ := p₁.append (⟨ev₂, run₂a, run₂b, bound₂⟩ : PairPath scope u₁ v₁ u₂ v₂ 878696)
  have scalar₂a : localBlock u₂ 0 = scalar a := by
    refine (Cursor.keepsBlock e c₁a (c₂a.stack.trans c₁a.stack.symm) 0 (by decide) ?_).trans a₁
    intro p inside
    apply keep₂a p
    · exact Cursor.blockDisjoint e c₁a 0 8 1160 (by decide) (by decide) (by decide) p inside
    · exact Cursor.blockDisjoint e c₁a 0 1168 8 (by decide) (by decide) (by decide) p inside
    · exact Cursor.blockDisjoint e c₁a 0 1528 128 (by decide) (by decide) (by decide) p inside
  have pref₂a : localBlock u₂ 32 = noncePrefix a := by
    refine (Cursor.keepsBlock e c₁a (c₂a.stack.trans c₁a.stack.symm) 32 (by decide) ?_).trans pref₁a
    intro p inside
    apply keep₂a p
    · exact Cursor.blockDisjoint e c₁a 32 8 1160 (by decide) (by decide) (by decide) p inside
    · exact Cursor.blockDisjoint e c₁a 32 1168 8 (by decide) (by decide) (by decide) p inside
    · exact Cursor.blockDisjoint e c₁a 32 1528 128 (by decide) (by decide) (by decide) p inside
  have scalar₂b : localBlock v₂ 0 = scalar b := by
    refine (Cursor.keepsBlock f c₁b (c₂b.stack.trans c₁b.stack.symm) 0 (by decide) ?_).trans b₁
    intro p inside
    apply keep₂b p
    · exact Cursor.blockDisjoint f c₁b 0 8 1160 (by decide) (by decide) (by decide) p inside
    · exact Cursor.blockDisjoint f c₁b 0 1168 8 (by decide) (by decide) (by decide) p inside
    · exact Cursor.blockDisjoint f c₁b 0 1528 128 (by decide) (by decide) (by decide) p inside
  have pref₂b : localBlock v₂ 32 = noncePrefix b := by
    refine (Cursor.keepsBlock f c₁b (c₂b.stack.trans c₁b.stack.symm) 32 (by decide) ?_).trans pref₁b
    intro p inside
    apply keep₂b p
    · exact Cursor.blockDisjoint f c₁b 32 8 1160 (by decide) (by decide) (by decide) p inside
    · exact Cursor.blockDisjoint f c₁b 32 1168 8 (by decide) (by decide) (by decide) p inside
    · exact Cursor.blockDisjoint f c₁b 32 1528 128 (by decide) (by decide) (by decide) p inside

  obtain ⟨u₃, v₃, ev₃, run₃a, run₃b, bound₃, c₃a, c₃b, pub₃a, pub₃b, keep₃a, keep₃b⟩ :=
    Encode.pairedStage a b .publicKey p₂.left p₂.right c₂a c₂b same.stack _ _ pointA pointB
  let p₃ := p₂.append (⟨ev₃, run₃a, run₃b, bound₃⟩ :
    PairPath scope u₂ v₂ u₃ v₃ (Crypto.Ed25519.PointEncode.X86_64.instructionBound + 3))
  have scalar₃a : localBlock u₃ 0 = scalar a := by
    refine (Cursor.keepsBlock e c₂a (c₃a.stack.trans c₂a.stack.symm) 0 (by decide) ?_).trans scalar₂a
    intro p inside
    apply keep₃a p
    · exact Cursor.blockDisjoint e c₂a 0 776 392 (by decide) (by decide) (by decide) p inside
    · exact Cursor.blockDisjoint e c₂a 0 1168 8 (by decide) (by decide) (by decide) p inside
    · exact Cursor.blockDisjoint e c₂a 0 1272 32 (by decide) (by decide) (by decide) p inside
  have pref₃a : localBlock u₃ 32 = noncePrefix a := by
    refine (Cursor.keepsBlock e c₂a (c₃a.stack.trans c₂a.stack.symm) 32 (by decide) ?_).trans pref₂a
    intro p inside
    apply keep₃a p
    · exact Cursor.blockDisjoint e c₂a 32 776 392 (by decide) (by decide) (by decide) p inside
    · exact Cursor.blockDisjoint e c₂a 32 1168 8 (by decide) (by decide) (by decide) p inside
    · exact Cursor.blockDisjoint e c₂a 32 1272 32 (by decide) (by decide) (by decide) p inside
  have scalar₃b : localBlock v₃ 0 = scalar b := by
    refine (Cursor.keepsBlock f c₂b (c₃b.stack.trans c₂b.stack.symm) 0 (by decide) ?_).trans scalar₂b
    intro p inside
    apply keep₃b p
    · exact Cursor.blockDisjoint f c₂b 0 776 392 (by decide) (by decide) (by decide) p inside
    · exact Cursor.blockDisjoint f c₂b 0 1168 8 (by decide) (by decide) (by decide) p inside
    · exact Cursor.blockDisjoint f c₂b 0 1272 32 (by decide) (by decide) (by decide) p inside
  have pref₃b : localBlock v₃ 32 = noncePrefix b := by
    refine (Cursor.keepsBlock f c₂b (c₃b.stack.trans c₂b.stack.symm) 32 (by decide) ?_).trans pref₂b
    intro p inside
    apply keep₃b p
    · exact Cursor.blockDisjoint f c₂b 32 776 392 (by decide) (by decide) (by decide) p inside
    · exact Cursor.blockDisjoint f c₂b 32 1168 8 (by decide) (by decide) (by decide) p inside
    · exact Cursor.blockDisjoint f c₂b 32 1272 32 (by decide) (by decide) (by decide) p inside

  obtain ⟨u₄, v₄, ev₄, run₄a, run₄b, bound₄, c₄a, c₄b, digestA, digestB, keep₄a, keep₄b⟩ :=
    Digest.pairedStage a b .nonce p₃.left p₃.right c₃a c₃b same.stack same.message same.offset same.count
      ⟨(noncePrefix a).toArray⟩ ⟨(noncePrefix b).toArray⟩
      (by simp [ByteArray.size, Digest.Slot.words]) (by simp [ByteArray.size, Digest.Slot.words])
      (prefix_bytes pref₃a) (prefix_bytes pref₃b)
  let p₄ := p₃.append (⟨ev₄, run₄a, run₄b, bound₄⟩ :
    PairPath scope u₃ v₃ u₄ v₄ (13000 * a.message.bytes.size + 930006))
  have scalar₄a : localBlock u₄ 0 = scalar a := by
    refine (Cursor.keepsBlock e c₃a (c₄a.stack.trans c₃a.stack.symm) 0 (by decide) ?_).trans scalar₃a
    intro p inside
    apply keep₄a p
    rintro (h | h | h)
    · exact Cursor.blockDisjoint e c₃a 0 64 1104 (by decide) (by decide) (by decide) p inside h
    · exact Cursor.blockDisjoint e c₃a 0 1168 8 (by decide) (by decide) (by decide) p inside h
    · exact Cursor.blockDisjoint e c₃a 0 1304 64 (by decide) (by decide) (by decide) p inside h
  have pub₄a : localBlock u₄ 96 = publicKey a := by
    refine (Cursor.keepsBlock e c₃a (c₄a.stack.trans c₃a.stack.symm) 96 (by decide) ?_).trans pub₃a
    intro p inside
    apply keep₄a p
    rintro (h | h | h)
    · exact Cursor.blockDisjoint e c₃a 96 64 1104 (by decide) (by decide) (by decide) p inside h
    · exact Cursor.blockDisjoint e c₃a 96 1168 8 (by decide) (by decide) (by decide) p inside h
    · exact Cursor.blockDisjoint e c₃a 96 1304 64 (by decide) (by decide) (by decide) p inside h
  have scalar₄b : localBlock v₄ 0 = scalar b := by
    refine (Cursor.keepsBlock f c₃b (c₄b.stack.trans c₃b.stack.symm) 0 (by decide) ?_).trans scalar₃b
    intro p inside
    apply keep₄b p
    rintro (h | h | h)
    · exact Cursor.blockDisjoint f c₃b 0 64 1104 (by decide) (by decide) (by decide) p inside h
    · exact Cursor.blockDisjoint f c₃b 0 1168 8 (by decide) (by decide) (by decide) p inside h
    · exact Cursor.blockDisjoint f c₃b 0 1304 64 (by decide) (by decide) (by decide) p inside h
  have pub₄b : localBlock v₄ 96 = publicKey b := by
    refine (Cursor.keepsBlock f c₃b (c₄b.stack.trans c₃b.stack.symm) 96 (by decide) ?_).trans pub₃b
    intro p inside
    apply keep₄b p
    rintro (h | h | h)
    · exact Cursor.blockDisjoint f c₃b 96 64 1104 (by decide) (by decide) (by decide) p inside h
    · exact Cursor.blockDisjoint f c₃b 96 1168 8 (by decide) (by decide) (by decide) p inside h
    · exact Cursor.blockDisjoint f c₃b 96 1304 64 (by decide) (by decide) (by decide) p inside h

  obtain ⟨u₅, v₅, ev₅, run₅a, run₅b, bound₅, c₅a, c₅b, nonceA, nonceB, keep₅a, keep₅b⟩ :=
    Reduction.pairedStage a b .nonce p₄.left p₄.right c₄a c₄b same.stack
  let p₅ := p₄.append (⟨ev₅, run₅a, run₅b, bound₅⟩ : PairPath scope u₄ v₄ u₅ v₅ 1000)
  have scalar₅a : localBlock u₅ 0 = scalar a := by
    refine (Cursor.keepsBlock e c₄a (c₅a.stack.trans c₄a.stack.symm) 0 (by decide) ?_).trans scalar₄a
    intro p inside
    apply keep₅a p
    rintro (h | h | h)
    · exact Cursor.blockDisjoint e c₄a 0 928 240 (by decide) (by decide) (by decide) p inside h
    · exact Cursor.blockDisjoint e c₄a 0 1168 8 (by decide) (by decide) (by decide) p inside h
    · exact Cursor.blockDisjoint e c₄a 0 1432 32 (by decide) (by decide) (by decide) p inside h
  have pub₅a : localBlock u₅ 96 = publicKey a := by
    refine (Cursor.keepsBlock e c₄a (c₅a.stack.trans c₄a.stack.symm) 96 (by decide) ?_).trans pub₄a
    intro p inside
    apply keep₅a p
    rintro (h | h | h)
    · exact Cursor.blockDisjoint e c₄a 96 928 240 (by decide) (by decide) (by decide) p inside h
    · exact Cursor.blockDisjoint e c₄a 96 1168 8 (by decide) (by decide) (by decide) p inside h
    · exact Cursor.blockDisjoint e c₄a 96 1432 32 (by decide) (by decide) (by decide) p inside h
  have scalar₅b : localBlock v₅ 0 = scalar b := by
    refine (Cursor.keepsBlock f c₄b (c₅b.stack.trans c₄b.stack.symm) 0 (by decide) ?_).trans scalar₄b
    intro p inside
    apply keep₅b p
    rintro (h | h | h)
    · exact Cursor.blockDisjoint f c₄b 0 928 240 (by decide) (by decide) (by decide) p inside h
    · exact Cursor.blockDisjoint f c₄b 0 1168 8 (by decide) (by decide) (by decide) p inside h
    · exact Cursor.blockDisjoint f c₄b 0 1432 32 (by decide) (by decide) (by decide) p inside h
  have pub₅b : localBlock v₅ 96 = publicKey b := by
    refine (Cursor.keepsBlock f c₄b (c₅b.stack.trans c₄b.stack.symm) 96 (by decide) ?_).trans pub₄b
    intro p inside
    apply keep₅b p
    rintro (h | h | h)
    · exact Cursor.blockDisjoint f c₄b 96 928 240 (by decide) (by decide) (by decide) p inside h
    · exact Cursor.blockDisjoint f c₄b 96 1168 8 (by decide) (by decide) (by decide) p inside h
    · exact Cursor.blockDisjoint f c₄b 96 1432 32 (by decide) (by decide) (by decide) p inside h

  have nonceVa : localBlock u₅ 256 = reducedNonce a := by
    simpa only [Reduction.Slot.dest, Reduction.Slot.hash, digestA] using nonceA
  have nonceVb : localBlock v₅ 256 = reducedNonce b := by
    simpa only [Reduction.Slot.dest, Reduction.Slot.hash, digestB] using nonceB
  exact ⟨u₅, v₅, ⟨p₅.weaken (by omega)⟩, c₅a, c₅b, scalar₅a, scalar₅b, pub₅a, pub₅b, nonceVa, nonceVb⟩


abbrev limit (count : Nat) := 26000 * count + 4000000 + 2 * Crypto.Ed25519.PointEncode.X86_64.instructionBound

abbrev challengeLimit (count : Nat) := 26000 * count + 3900000 +
    2 * Crypto.Ed25519.PointEncode.X86_64.instructionBound

abbrev noncePointLimit (count : Nat) := 13000 * count + 2800000 +
    2 * Crypto.Ed25519.PointEncode.X86_64.instructionBound

set_option maxHeartbeats 5000000 in
theorem throughNoncePoint {profile base scope s t}
    (a : RootInput profile base scope s) (b : RootInput profile base scope t)
    (same : PubliclyAgrees a b) :
    ∃ u v, Nonempty (PairPath scope s t u v (noncePointLimit a.message.bytes.size)) ∧
      Cursor base s u 175 ∧ Cursor base t v 175 ∧
      localBlock u 0 = scalar a ∧ localBlock v 0 = scalar b ∧
      localBlock u 64 = encodedNonce a ∧ localBlock v 64 = encodedNonce b ∧
      localBlock u 96 = publicKey a ∧ localBlock v 96 = publicKey b ∧
      localBlock u 256 = reducedNonce a ∧ localBlock v 256 = reducedNonce b := by
  let e := a.toEntryInput
  let f := b.toEntryInput
  obtain ⟨u₅, v₅, ⟨p₅⟩, c₅a, c₅b, scalar₅a, scalar₅b, pub₅a, pub₅b, nonce₅a, nonce₅b⟩ :=
    throughNonce a b same
  obtain ⟨u₆, v₆, ev₆, run₆a, run₆b, bound₆, c₆a, c₆b, pointA, pointB, keep₆a, keep₆b⟩ :=
    Multiply.pairedStage a b .nonce p₅.left p₅.right c₅a c₅b same.stack _ _ nonce₅a nonce₅b
  let p₆ := p₅.append (⟨ev₆, run₆a, run₆b, bound₆⟩ : PairPath scope u₅ v₅ u₆ v₆ 878696)
  have scalar₆a : localBlock u₆ 0 = scalar a := by
    refine (Cursor.keepsBlock e c₅a (c₆a.stack.trans c₅a.stack.symm) 0 (by decide) ?_).trans scalar₅a
    intro p inside
    apply keep₆a p
    · exact Cursor.blockDisjoint e c₅a 0 8 1160 (by decide) (by decide) (by decide) p inside
    · exact Cursor.blockDisjoint e c₅a 0 1168 8 (by decide) (by decide) (by decide) p inside
    · exact Cursor.blockDisjoint e c₅a 0 1528 128 (by decide) (by decide) (by decide) p inside
  have scalar₆b : localBlock v₆ 0 = scalar b := by
    refine (Cursor.keepsBlock f c₅b (c₆b.stack.trans c₅b.stack.symm) 0 (by decide) ?_).trans scalar₅b
    intro p inside
    apply keep₆b p
    · exact Cursor.blockDisjoint f c₅b 0 8 1160 (by decide) (by decide) (by decide) p inside
    · exact Cursor.blockDisjoint f c₅b 0 1168 8 (by decide) (by decide) (by decide) p inside
    · exact Cursor.blockDisjoint f c₅b 0 1528 128 (by decide) (by decide) (by decide) p inside
  have pub₆a : localBlock u₆ 96 = publicKey a := by
    refine (Cursor.keepsBlock e c₅a (c₆a.stack.trans c₅a.stack.symm) 96 (by decide) ?_).trans pub₅a
    intro p inside
    apply keep₆a p
    · exact Cursor.blockDisjoint e c₅a 96 8 1160 (by decide) (by decide) (by decide) p inside
    · exact Cursor.blockDisjoint e c₅a 96 1168 8 (by decide) (by decide) (by decide) p inside
    · exact Cursor.blockDisjoint e c₅a 96 1528 128 (by decide) (by decide) (by decide) p inside
  have pub₆b : localBlock v₆ 96 = publicKey b := by
    refine (Cursor.keepsBlock f c₅b (c₆b.stack.trans c₅b.stack.symm) 96 (by decide) ?_).trans pub₅b
    intro p inside
    apply keep₆b p
    · exact Cursor.blockDisjoint f c₅b 96 8 1160 (by decide) (by decide) (by decide) p inside
    · exact Cursor.blockDisjoint f c₅b 96 1168 8 (by decide) (by decide) (by decide) p inside
    · exact Cursor.blockDisjoint f c₅b 96 1528 128 (by decide) (by decide) (by decide) p inside
  have nonce₆a : localBlock u₆ 256 = reducedNonce a := by
    refine (Cursor.keepsBlock e c₅a (c₆a.stack.trans c₅a.stack.symm) 256 (by decide) ?_).trans nonce₅a
    intro p inside
    apply keep₆a p
    · exact Cursor.blockDisjoint e c₅a 256 8 1160 (by decide) (by decide) (by decide) p inside
    · exact Cursor.blockDisjoint e c₅a 256 1168 8 (by decide) (by decide) (by decide) p inside
    · exact Cursor.blockDisjoint e c₅a 256 1528 128 (by decide) (by decide) (by decide) p inside
  have nonce₆b : localBlock v₆ 256 = reducedNonce b := by
    refine (Cursor.keepsBlock f c₅b (c₆b.stack.trans c₅b.stack.symm) 256 (by decide) ?_).trans nonce₅b
    intro p inside
    apply keep₆b p
    · exact Cursor.blockDisjoint f c₅b 256 8 1160 (by decide) (by decide) (by decide) p inside
    · exact Cursor.blockDisjoint f c₅b 256 1168 8 (by decide) (by decide) (by decide) p inside
    · exact Cursor.blockDisjoint f c₅b 256 1528 128 (by decide) (by decide) (by decide) p inside

  obtain ⟨u₇, v₇, ev₇, run₇a, run₇b, bound₇, c₇a, c₇b, encoded₇a, encoded₇b, keep₇a, keep₇b⟩ :=
    Encode.pairedStage a b .nonce p₆.left p₆.right c₆a c₆b same.stack _ _ pointA pointB
  let p₇ := p₆.append (⟨ev₇, run₇a, run₇b, bound₇⟩ :
    PairPath scope u₆ v₆ u₇ v₇ (Crypto.Ed25519.PointEncode.X86_64.instructionBound + 3))
  have scalar₇a : localBlock u₇ 0 = scalar a := by
    refine (Cursor.keepsBlock e c₆a (c₇a.stack.trans c₆a.stack.symm) 0 (by decide) ?_).trans scalar₆a
    intro p inside
    apply keep₇a p
    · exact Cursor.blockDisjoint e c₆a 0 776 392 (by decide) (by decide) (by decide) p inside
    · exact Cursor.blockDisjoint e c₆a 0 1168 8 (by decide) (by decide) (by decide) p inside
    · exact Cursor.blockDisjoint e c₆a 0 1240 32 (by decide) (by decide) (by decide) p inside
  have scalar₇b : localBlock v₇ 0 = scalar b := by
    refine (Cursor.keepsBlock f c₆b (c₇b.stack.trans c₆b.stack.symm) 0 (by decide) ?_).trans scalar₆b
    intro p inside
    apply keep₇b p
    · exact Cursor.blockDisjoint f c₆b 0 776 392 (by decide) (by decide) (by decide) p inside
    · exact Cursor.blockDisjoint f c₆b 0 1168 8 (by decide) (by decide) (by decide) p inside
    · exact Cursor.blockDisjoint f c₆b 0 1240 32 (by decide) (by decide) (by decide) p inside
  have pub₇a : localBlock u₇ 96 = publicKey a := by
    refine (Cursor.keepsBlock e c₆a (c₇a.stack.trans c₆a.stack.symm) 96 (by decide) ?_).trans pub₆a
    intro p inside
    apply keep₇a p
    · exact Cursor.blockDisjoint e c₆a 96 776 392 (by decide) (by decide) (by decide) p inside
    · exact Cursor.blockDisjoint e c₆a 96 1168 8 (by decide) (by decide) (by decide) p inside
    · exact Cursor.blockDisjoint e c₆a 96 1240 32 (by decide) (by decide) (by decide) p inside
  have pub₇b : localBlock v₇ 96 = publicKey b := by
    refine (Cursor.keepsBlock f c₆b (c₇b.stack.trans c₆b.stack.symm) 96 (by decide) ?_).trans pub₆b
    intro p inside
    apply keep₇b p
    · exact Cursor.blockDisjoint f c₆b 96 776 392 (by decide) (by decide) (by decide) p inside
    · exact Cursor.blockDisjoint f c₆b 96 1168 8 (by decide) (by decide) (by decide) p inside
    · exact Cursor.blockDisjoint f c₆b 96 1240 32 (by decide) (by decide) (by decide) p inside
  have nonce₇a : localBlock u₇ 256 = reducedNonce a := by
    refine (Cursor.keepsBlock e c₆a (c₇a.stack.trans c₆a.stack.symm) 256 (by decide) ?_).trans nonce₆a
    intro p inside
    apply keep₇a p
    · exact Cursor.blockDisjoint e c₆a 256 776 392 (by decide) (by decide) (by decide) p inside
    · exact Cursor.blockDisjoint e c₆a 256 1168 8 (by decide) (by decide) (by decide) p inside
    · exact Cursor.blockDisjoint e c₆a 256 1240 32 (by decide) (by decide) (by decide) p inside
  have nonce₇b : localBlock v₇ 256 = reducedNonce b := by
    refine (Cursor.keepsBlock f c₆b (c₇b.stack.trans c₆b.stack.symm) 256 (by decide) ?_).trans nonce₆b
    intro p inside
    apply keep₇b p
    · exact Cursor.blockDisjoint f c₆b 256 776 392 (by decide) (by decide) (by decide) p inside
    · exact Cursor.blockDisjoint f c₆b 256 1168 8 (by decide) (by decide) (by decide) p inside
    · exact Cursor.blockDisjoint f c₆b 256 1240 32 (by decide) (by decide) (by decide) p inside

  exact ⟨u₇, v₇, ⟨p₇.weaken (by unfold noncePointLimit; omega)⟩, c₇a, c₇b, scalar₇a, scalar₇b,
    encoded₇a, encoded₇b, pub₇a, pub₇b, nonce₇a, nonce₇b⟩

theorem challengePaired {profile base scope s t u v events}
    (a : RootInput profile base scope s) (b : RootInput profile base scope t)
    (same : PubliclyAgrees a b)
    (frontA : Replay scope s events u) (frontB : Replay scope t events v)
    (cA : Cursor base s u 175) (cB : Cursor base t v 175)
    (rA aA rB aB : Vector UInt8 32)
    (ru : localBlock u 64 = rA) (au : localBlock u 96 = aA)
    (rv : localBlock v 64 = rB) (av : localBlock v 96 = aB) :
    ∃ x y suffix, Replay scope u suffix x ∧ Replay scope v suffix y ∧
      suffix.length ≤ 13000 * a.message.bytes.size + 930006 ∧
      Cursor base s x 203 ∧ Cursor base t y 203 ∧
      Digest.digestAt .challenge x = (Crypto.Reference.Ed25519HashRFC.reference ⟨(rA ++ aA).toArray⟩ a.message.bytes).2 ∧
      Digest.digestAt .challenge y = (Crypto.Reference.Ed25519HashRFC.reference ⟨(rB ++ aB).toArray⟩ b.message.bytes).2 ∧
      (∀ p, ¬Digest.writes .challenge s p → x.mem.read p = u.mem.read p) ∧
      (∀ p, ¬Digest.writes .challenge t p → y.mem.read p = v.mem.read p) := by
  apply Digest.pairedStage a b .challenge frontA frontB cA cB same.stack same.message same.offset same.count
    ⟨(rA ++ aA).toArray⟩ ⟨(rB ++ aB).toArray⟩
  · simp only [ByteArray.size, Vector.size_toArray, Digest.Slot.words]
  · simp only [ByteArray.size, Vector.size_toArray, Digest.Slot.words]
  · intro i
    exact challenge_bytes ru au i
  · intro i
    exact challenge_bytes rv av i

set_option maxHeartbeats 5000000 in
theorem throughChallenge {profile base scope s t}
    (a : RootInput profile base scope s) (b : RootInput profile base scope t)
    (same : PubliclyAgrees a b) :
    ∃ u v, Nonempty (PairPath scope s t u v (challengeLimit a.message.bytes.size)) ∧
      Cursor base s u 224 ∧ Cursor base t v 224 ∧
      localBlock u 0 = scalar a ∧ localBlock v 0 = scalar b ∧
      localBlock u 64 = encodedNonce a ∧ localBlock v 64 = encodedNonce b ∧
      localBlock u 256 = reducedNonce a ∧ localBlock v 256 = reducedNonce b ∧
      localBlock u 288 = reducedChallenge a ∧ localBlock v 288 = reducedChallenge b := by
  let e := a.toEntryInput
  let f := b.toEntryInput
  obtain ⟨u₇, v₇, ⟨p₇⟩, c₇a, c₇b, scalar₇a, scalar₇b, encoded₇a, encoded₇b, pub₇a, pub₇b,
    nonce₇a, nonce₇b⟩ := throughNoncePoint a b same
  obtain ⟨u₈, v₈, ev₈, run₈a, run₈b, bound₈, c₈a, c₈b, digestA, digestB, keep₈a, keep₈b⟩ :=
    challengePaired a b same p₇.left p₇.right c₇a c₇b
      (encodedNonce a) (publicKey a) (encodedNonce b) (publicKey b) encoded₇a pub₇a encoded₇b pub₇b
  let p₈ := p₇.append (⟨ev₈, run₈a, run₈b, bound₈⟩ :
    PairPath scope u₇ v₇ u₈ v₈ (13000 * a.message.bytes.size + 930006))
  have scalar₈a : localBlock u₈ 0 = scalar a := by
    refine (Cursor.keepsBlock e c₇a (c₈a.stack.trans c₇a.stack.symm) 0 (by decide) ?_).trans scalar₇a
    intro p inside
    apply keep₈a p
    rintro (h | h | h)
    · exact Cursor.blockDisjoint e c₇a 0 64 1104 (by decide) (by decide) (by decide) p inside h
    · exact Cursor.blockDisjoint e c₇a 0 1168 8 (by decide) (by decide) (by decide) p inside h
    · exact Cursor.blockDisjoint e c₇a 0 1368 64 (by decide) (by decide) (by decide) p inside h
  have scalar₈b : localBlock v₈ 0 = scalar b := by
    refine (Cursor.keepsBlock f c₇b (c₈b.stack.trans c₇b.stack.symm) 0 (by decide) ?_).trans scalar₇b
    intro p inside
    apply keep₈b p
    rintro (h | h | h)
    · exact Cursor.blockDisjoint f c₇b 0 64 1104 (by decide) (by decide) (by decide) p inside h
    · exact Cursor.blockDisjoint f c₇b 0 1168 8 (by decide) (by decide) (by decide) p inside h
    · exact Cursor.blockDisjoint f c₇b 0 1368 64 (by decide) (by decide) (by decide) p inside h
  have encoded₈a : localBlock u₈ 64 = encodedNonce a := by
    refine (Cursor.keepsBlock e c₇a (c₈a.stack.trans c₇a.stack.symm) 64 (by decide) ?_).trans encoded₇a
    intro p inside
    apply keep₈a p
    rintro (h | h | h)
    · exact Cursor.blockDisjoint e c₇a 64 64 1104 (by decide) (by decide) (by decide) p inside h
    · exact Cursor.blockDisjoint e c₇a 64 1168 8 (by decide) (by decide) (by decide) p inside h
    · exact Cursor.blockDisjoint e c₇a 64 1368 64 (by decide) (by decide) (by decide) p inside h
  have encoded₈b : localBlock v₈ 64 = encodedNonce b := by
    refine (Cursor.keepsBlock f c₇b (c₈b.stack.trans c₇b.stack.symm) 64 (by decide) ?_).trans encoded₇b
    intro p inside
    apply keep₈b p
    rintro (h | h | h)
    · exact Cursor.blockDisjoint f c₇b 64 64 1104 (by decide) (by decide) (by decide) p inside h
    · exact Cursor.blockDisjoint f c₇b 64 1168 8 (by decide) (by decide) (by decide) p inside h
    · exact Cursor.blockDisjoint f c₇b 64 1368 64 (by decide) (by decide) (by decide) p inside h
  have nonce₈a : localBlock u₈ 256 = reducedNonce a := by
    refine (Cursor.keepsBlock e c₇a (c₈a.stack.trans c₇a.stack.symm) 256 (by decide) ?_).trans nonce₇a
    intro p inside
    apply keep₈a p
    rintro (h | h | h)
    · exact Cursor.blockDisjoint e c₇a 256 64 1104 (by decide) (by decide) (by decide) p inside h
    · exact Cursor.blockDisjoint e c₇a 256 1168 8 (by decide) (by decide) (by decide) p inside h
    · exact Cursor.blockDisjoint e c₇a 256 1368 64 (by decide) (by decide) (by decide) p inside h
  have nonce₈b : localBlock v₈ 256 = reducedNonce b := by
    refine (Cursor.keepsBlock f c₇b (c₈b.stack.trans c₇b.stack.symm) 256 (by decide) ?_).trans nonce₇b
    intro p inside
    apply keep₈b p
    rintro (h | h | h)
    · exact Cursor.blockDisjoint f c₇b 256 64 1104 (by decide) (by decide) (by decide) p inside h
    · exact Cursor.blockDisjoint f c₇b 256 1168 8 (by decide) (by decide) (by decide) p inside h
    · exact Cursor.blockDisjoint f c₇b 256 1368 64 (by decide) (by decide) (by decide) p inside h

  obtain ⟨u₉, v₉, ev₉, run₉a, run₉b, bound₉, c₉a, c₉b, challengeA, challengeB, keep₉a, keep₉b⟩ :=
    Reduction.pairedStage a b .challenge p₈.left p₈.right c₈a c₈b same.stack
  let p₉ := p₈.append (⟨ev₉, run₉a, run₉b, bound₉⟩ : PairPath scope u₈ v₈ u₉ v₉ 1000)
  have challenge₉a : localBlock u₉ 288 = reducedChallenge a := by
    simpa only [Reduction.Slot.dest, Reduction.Slot.hash, digestA] using challengeA
  have challenge₉b : localBlock v₉ 288 = reducedChallenge b := by
    simpa only [Reduction.Slot.dest, Reduction.Slot.hash, digestB] using challengeB
  have scalar₉a : localBlock u₉ 0 = scalar a := by
    refine (Cursor.keepsBlock e c₈a (c₉a.stack.trans c₈a.stack.symm) 0 (by decide) ?_).trans scalar₈a
    intro p inside
    apply keep₉a p
    rintro (h | h | h)
    · exact Cursor.blockDisjoint e c₈a 0 928 240 (by decide) (by decide) (by decide) p inside h
    · exact Cursor.blockDisjoint e c₈a 0 1168 8 (by decide) (by decide) (by decide) p inside h
    · exact Cursor.blockDisjoint e c₈a 0 1464 32 (by decide) (by decide) (by decide) p inside h
  have scalar₉b : localBlock v₉ 0 = scalar b := by
    refine (Cursor.keepsBlock f c₈b (c₉b.stack.trans c₈b.stack.symm) 0 (by decide) ?_).trans scalar₈b
    intro p inside
    apply keep₉b p
    rintro (h | h | h)
    · exact Cursor.blockDisjoint f c₈b 0 928 240 (by decide) (by decide) (by decide) p inside h
    · exact Cursor.blockDisjoint f c₈b 0 1168 8 (by decide) (by decide) (by decide) p inside h
    · exact Cursor.blockDisjoint f c₈b 0 1464 32 (by decide) (by decide) (by decide) p inside h
  have encoded₉a : localBlock u₉ 64 = encodedNonce a := by
    refine (Cursor.keepsBlock e c₈a (c₉a.stack.trans c₈a.stack.symm) 64 (by decide) ?_).trans encoded₈a
    intro p inside
    apply keep₉a p
    rintro (h | h | h)
    · exact Cursor.blockDisjoint e c₈a 64 928 240 (by decide) (by decide) (by decide) p inside h
    · exact Cursor.blockDisjoint e c₈a 64 1168 8 (by decide) (by decide) (by decide) p inside h
    · exact Cursor.blockDisjoint e c₈a 64 1464 32 (by decide) (by decide) (by decide) p inside h
  have encoded₉b : localBlock v₉ 64 = encodedNonce b := by
    refine (Cursor.keepsBlock f c₈b (c₉b.stack.trans c₈b.stack.symm) 64 (by decide) ?_).trans encoded₈b
    intro p inside
    apply keep₉b p
    rintro (h | h | h)
    · exact Cursor.blockDisjoint f c₈b 64 928 240 (by decide) (by decide) (by decide) p inside h
    · exact Cursor.blockDisjoint f c₈b 64 1168 8 (by decide) (by decide) (by decide) p inside h
    · exact Cursor.blockDisjoint f c₈b 64 1464 32 (by decide) (by decide) (by decide) p inside h
  have nonce₉a : localBlock u₉ 256 = reducedNonce a := by
    refine (Cursor.keepsBlock e c₈a (c₉a.stack.trans c₈a.stack.symm) 256 (by decide) ?_).trans nonce₈a
    intro p inside
    apply keep₉a p
    rintro (h | h | h)
    · exact Cursor.blockDisjoint e c₈a 256 928 240 (by decide) (by decide) (by decide) p inside h
    · exact Cursor.blockDisjoint e c₈a 256 1168 8 (by decide) (by decide) (by decide) p inside h
    · exact Cursor.blockDisjoint e c₈a 256 1464 32 (by decide) (by decide) (by decide) p inside h
  have nonce₉b : localBlock v₉ 256 = reducedNonce b := by
    refine (Cursor.keepsBlock f c₈b (c₉b.stack.trans c₈b.stack.symm) 256 (by decide) ?_).trans nonce₈b
    intro p inside
    apply keep₉b p
    rintro (h | h | h)
    · exact Cursor.blockDisjoint f c₈b 256 928 240 (by decide) (by decide) (by decide) p inside h
    · exact Cursor.blockDisjoint f c₈b 256 1168 8 (by decide) (by decide) (by decide) p inside h
    · exact Cursor.blockDisjoint f c₈b 256 1464 32 (by decide) (by decide) (by decide) p inside h

  exact ⟨u₉, v₉, ⟨p₉.weaken (by unfold challengeLimit noncePointLimit; omega)⟩, c₉a, c₉b, scalar₉a, scalar₉b,
    encoded₉a, encoded₉b, nonce₉a, nonce₉b, challenge₉a, challenge₉b⟩

set_option maxHeartbeats 5000000 in
theorem throughScalars {profile base scope s t}
    (a : RootInput profile base scope s) (b : RootInput profile base scope t)
    (same : PubliclyAgrees a b) :
    ∃ u v, Nonempty (PairPath scope s t u v (limit a.message.bytes.size - 17)) ∧
      Cursor base s u 309 ∧ Cursor base t v 309 ∧
      localBlock u 64 = encodedNonce a ∧ localBlock v 64 = encodedNonce b ∧
      signatureBlock s u 32 = rfcS a ∧ signatureBlock t v 32 = rfcS b := by
  let e := a.toEntryInput
  let f := b.toEntryInput
  obtain ⟨u₉, v₉, ⟨p₉⟩, c₉a, c₉b, scalar₉a, scalar₉b, encoded₉a, encoded₉b, nonce₉a, nonce₉b,
    challenge₉a, challenge₉b⟩ := throughChallenge a b same
  have boundA : ofLE (Product.rightBytes .challenge u₉) < Crypto.Ed25519.ScalarAdd.order := by
    rw [Product.rightBytes, challenge₉a]
    exact reduced_bound _
  have boundB : ofLE (Product.rightBytes .challenge v₉) < Crypto.Ed25519.ScalarAdd.order := by
    rw [Product.rightBytes, challenge₉b]
    exact reduced_bound _
  obtain ⟨u₁₀, v₁₀, ev₁₀, run₁₀a, run₁₀b, bound₁₀, c₁₀a, c₁₀b, scaledA, scaledB, keep₁₀a, keep₁₀b⟩ :=
    Product.pairedStage a b .challenge p₉.left p₉.right c₉a c₉b same.stack boundA boundB
  let p₁₀ := p₉.append (⟨ev₁₀, run₁₀a, run₁₀b, bound₁₀⟩ : PairPath scope u₉ v₉ u₁₀ v₁₀ 300)
  have valA : localBlock u₁₀ 320 = scaled a := by
    simpa only [Product.Slot.dest, Product.Slot.left, Product.rightBytes, scalar₉a, challenge₉a] using scaledA
  have valB : localBlock v₁₀ 320 = scaled b := by
    simpa only [Product.Slot.dest, Product.Slot.left, Product.rightBytes, scalar₉b, challenge₉b] using scaledB
  have encoded₁₀a : localBlock u₁₀ 64 = encodedNonce a := by
    refine (Cursor.keepsBlock e c₉a (c₁₀a.stack.trans c₉a.stack.symm) 64 (by decide) ?_).trans encoded₉a
    intro p inside
    apply keep₁₀a p
    rintro (h | h | h)
    · exact Cursor.blockDisjoint e c₉a 64 1120 48 (by decide) (by decide) (by decide) p inside h
    · exact Cursor.blockDisjoint e c₉a 64 1168 8 (by decide) (by decide) (by decide) p inside h
    · exact Cursor.blockDisjoint e c₉a 64 1496 32 (by decide) (by decide) (by decide) p inside h
  have encoded₁₀b : localBlock v₁₀ 64 = encodedNonce b := by
    refine (Cursor.keepsBlock f c₉b (c₁₀b.stack.trans c₉b.stack.symm) 64 (by decide) ?_).trans encoded₉b
    intro p inside
    apply keep₁₀b p
    rintro (h | h | h)
    · exact Cursor.blockDisjoint f c₉b 64 1120 48 (by decide) (by decide) (by decide) p inside h
    · exact Cursor.blockDisjoint f c₉b 64 1168 8 (by decide) (by decide) (by decide) p inside h
    · exact Cursor.blockDisjoint f c₉b 64 1496 32 (by decide) (by decide) (by decide) p inside h
  have nonce₁₀a : localBlock u₁₀ 256 = reducedNonce a := by
    refine (Cursor.keepsBlock e c₉a (c₁₀a.stack.trans c₉a.stack.symm) 256 (by decide) ?_).trans nonce₉a
    intro p inside
    apply keep₁₀a p
    rintro (h | h | h)
    · exact Cursor.blockDisjoint e c₉a 256 1120 48 (by decide) (by decide) (by decide) p inside h
    · exact Cursor.blockDisjoint e c₉a 256 1168 8 (by decide) (by decide) (by decide) p inside h
    · exact Cursor.blockDisjoint e c₉a 256 1496 32 (by decide) (by decide) (by decide) p inside h
  have nonce₁₀b : localBlock v₁₀ 256 = reducedNonce b := by
    refine (Cursor.keepsBlock f c₉b (c₁₀b.stack.trans c₉b.stack.symm) 256 (by decide) ?_).trans nonce₉b
    intro p inside
    apply keep₁₀b p
    rintro (h | h | h)
    · exact Cursor.blockDisjoint f c₉b 256 1120 48 (by decide) (by decide) (by decide) p inside h
    · exact Cursor.blockDisjoint f c₉b 256 1168 8 (by decide) (by decide) (by decide) p inside h
    · exact Cursor.blockDisjoint f c₉b 256 1496 32 (by decide) (by decide) (by decide) p inside h

  obtain ⟨u₁₁, v₁₁, ev₁₁, run₁₁a, run₁₁b, bound₁₁, c₁₁a, c₁₁b, unscaledA, unscaledB, keep₁₁a, keep₁₁b⟩ :=
    Product.pairedStage a b .unscale p₁₀.left p₁₀.right c₁₀a c₁₀b same.stack r2_reduced r2_reduced
  let p₁₁ := p₁₀.append (⟨ev₁₁, run₁₁a, run₁₁b, bound₁₁⟩ : PairPath scope u₁₀ v₁₀ u₁₁ v₁₁ 300)
  have unscaledVa : localBlock u₁₁ 128 = unscaled a := by
    simpa only [Product.Slot.dest, Product.Slot.left, Product.rightBytes, valA] using unscaledA
  have unscaledVb : localBlock v₁₁ 128 = unscaled b := by
    simpa only [Product.Slot.dest, Product.Slot.left, Product.rightBytes, valB] using unscaledB
  have encoded₁₁a : localBlock u₁₁ 64 = encodedNonce a := by
    refine (Cursor.keepsBlock e c₁₀a (c₁₁a.stack.trans c₁₀a.stack.symm) 64 (by decide) ?_).trans encoded₁₀a
    intro p inside
    apply keep₁₁a p
    rintro (h | h | h)
    · exact Cursor.blockDisjoint e c₁₀a 64 1120 48 (by decide) (by decide) (by decide) p inside h
    · exact Cursor.blockDisjoint e c₁₀a 64 1168 8 (by decide) (by decide) (by decide) p inside h
    · exact Cursor.blockDisjoint e c₁₀a 64 1304 32 (by decide) (by decide) (by decide) p inside h
  have encoded₁₁b : localBlock v₁₁ 64 = encodedNonce b := by
    refine (Cursor.keepsBlock f c₁₀b (c₁₁b.stack.trans c₁₀b.stack.symm) 64 (by decide) ?_).trans encoded₁₀b
    intro p inside
    apply keep₁₁b p
    rintro (h | h | h)
    · exact Cursor.blockDisjoint f c₁₀b 64 1120 48 (by decide) (by decide) (by decide) p inside h
    · exact Cursor.blockDisjoint f c₁₀b 64 1168 8 (by decide) (by decide) (by decide) p inside h
    · exact Cursor.blockDisjoint f c₁₀b 64 1304 32 (by decide) (by decide) (by decide) p inside h
  have nonce₁₁a : localBlock u₁₁ 256 = reducedNonce a := by
    refine (Cursor.keepsBlock e c₁₀a (c₁₁a.stack.trans c₁₀a.stack.symm) 256 (by decide) ?_).trans nonce₁₀a
    intro p inside
    apply keep₁₁a p
    rintro (h | h | h)
    · exact Cursor.blockDisjoint e c₁₀a 256 1120 48 (by decide) (by decide) (by decide) p inside h
    · exact Cursor.blockDisjoint e c₁₀a 256 1168 8 (by decide) (by decide) (by decide) p inside h
    · exact Cursor.blockDisjoint e c₁₀a 256 1304 32 (by decide) (by decide) (by decide) p inside h
  have nonce₁₁b : localBlock v₁₁ 256 = reducedNonce b := by
    refine (Cursor.keepsBlock f c₁₀b (c₁₁b.stack.trans c₁₀b.stack.symm) 256 (by decide) ?_).trans nonce₁₀b
    intro p inside
    apply keep₁₁b p
    rintro (h | h | h)
    · exact Cursor.blockDisjoint f c₁₀b 256 1120 48 (by decide) (by decide) (by decide) p inside h
    · exact Cursor.blockDisjoint f c₁₀b 256 1168 8 (by decide) (by decide) (by decide) p inside h
    · exact Cursor.blockDisjoint f c₁₀b 256 1304 32 (by decide) (by decide) (by decide) p inside h

  obtain ⟨u₁₂, v₁₂, ev₁₂, run₁₂a, run₁₂b, bound₁₂, c₁₂a, c₁₂b, sumA, sumB, keep₁₂a, keep₁₂b⟩ :=
    Sum.pairedStage a b p₁₁.left p₁₁.right c₁₁a c₁₁b same.stack same.signature
      (nonce₁₁a.symm ▸ reduced_bound _) (unscaledVa.symm ▸ product_bound _ _)
      (nonce₁₁b.symm ▸ reduced_bound _) (unscaledVb.symm ▸ product_bound _ _)
  let p₁₂ := p₁₁.append (⟨ev₁₂, run₁₂a, run₁₂b, bound₁₂⟩ : PairPath scope u₁₁ v₁₁ u₁₂ v₁₂ 34)
  have sumVa : signatureBlock s u₁₂ 32 = rfcS a := by
    simpa only [signatureBlock, nonce₁₁a, unscaledVa] using sumA
  have sumVb : signatureBlock t v₁₂ 32 = rfcS b := by
    simpa only [signatureBlock, nonce₁₁b, unscaledVb] using sumB
  have encoded₁₂a : localBlock u₁₂ 64 = encodedNonce a := by
    refine (Cursor.keepsBlock e c₁₁a (c₁₂a.stack.trans c₁₁a.stack.symm) 64 (by decide) ?_).trans encoded₁₁a
    intro p inside
    apply keep₁₂a p
    rintro (h | h)
    · exact Cursor.blockDisjoint e c₁₁a 64 1168 8 (by decide) (by decide) (by decide) p inside h
    · exact a.signature.apart p
        ⟨Crypto.HMACSHA256.regionSlice_inside _ 32 32 a.signature.extent (by change 64 ≤ 64; decide) p h,
          e.framePart 1240 32 (by decide) p inside⟩
  have encoded₁₂b : localBlock v₁₂ 64 = encodedNonce b := by
    refine (Cursor.keepsBlock f c₁₁b (c₁₂b.stack.trans c₁₁b.stack.symm) 64 (by decide) ?_).trans encoded₁₁b
    intro p inside
    apply keep₁₂b p
    rintro (h | h)
    · exact Cursor.blockDisjoint f c₁₁b 64 1168 8 (by decide) (by decide) (by decide) p inside h
    · exact b.signature.apart p
        ⟨Crypto.HMACSHA256.regionSlice_inside _ 32 32 b.signature.extent (by change 64 ≤ 64; decide) p h,
          f.framePart 1240 32 (by decide) p inside⟩

  exact ⟨u₁₂, v₁₂, ⟨p₁₂.weaken (by unfold limit challengeLimit; omega)⟩, c₁₂a, c₁₂b, encoded₁₂a, encoded₁₂b, sumVa, sumVb⟩

#print axioms throughScalars

end Crypto.Ed25519.Sign.X86_64
