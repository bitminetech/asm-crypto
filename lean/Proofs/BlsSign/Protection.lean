import Proofs.BlsSign.Result

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 850000

namespace Crypto.BlsSign

open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion stackRegion_valid stackRegion_slice)
open Crypto.BlsG2Double (readPoint pointRegion)
open Crypto.BlsXmd.ARM64 (Same)

open Crypto.BlsHashToG2Point (Input)

open Crypto.BlsSecretKey (KeyBytes)
open Crypto.BlsG2Compress (outputBytes)
open EthLib.Base (packBytes)
open EthLib.Cryptography.Bls.Signatures (DST)

structure Protection (l : Layout) (msg : Input l.child l.msg) (dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST)
    (sc : BorrowScope) (sp : Address) (d : Nat) : Prop where
  separate : l.scratch.Disjoint l.out
  msgAligned : msg.region.base.toNat % 8 = 0
  dstAligned : dst.region.base.toNat % 8 = 0
  msgSize : msg.size < 2^64
  dstSize : dst.size < 2^64
  msgSeparate : msg.region.Disjoint l.out
  dstSeparate : dst.region.Disjoint l.out
  keyHeld : ∀ p, l.secret.Contains p → sc.shared p
  msgHeld : ∀ p, msg.region.Contains p → sc.shared p
  dstHeld : ∀ p, dst.region.Contains p → sc.shared p
  writes : ∀ p, sc.exclusive p ↔ l.scratch.Contains p ∨
    l.out.Contains p ∨ (stackRegion sp d).Contains p
  distinct : ∀ p, sc.shared p → ¬sc.exclusive p



structure Published (l : Layout) (key : KeyBytes) (sc : BorrowScope) (sp : Address) (d : Nat)
    (initial current : Arm64.Memory) (code : Address) : Prop where
  status : code = Crypto.BlsSign.status key l.msg l.scratch.bytes
  sufficient : l.fits → code ≠ 1#64
  insufficient : (BlsSecretKey.reference key).isSome = true → ¬l.fits → code = 1#64
  invalid : BlsSecretKey.reference key = none → code = 4#64
  result : code = 0#64 → reference key l.msg = .ok (packBytes (outputBytes current l.output))
  rejected : code ≠ 0#64 → code ≠ 1#64 → ∃ err, reference key l.msg = .error err
  failure : code ≠ 0#64 → Same initial current l.out
  early : code = 1#64 ∨ code = 4#64 → Same initial current l.scratch
  header : current.read64 l.scratch.base = initial.read64 l.scratch.base
  frame : ∀ p, sc.protected p → ¬l.work.Contains p → ¬l.out.Contains p →
    ¬(stackRegion sp d).Contains p → current.cells p = initial.cells p

variable {key : KeyBytes} {l : Layout} {sc : BorrowScope} {sp code : Address} {d : Nat} {m n o : Arm64.Memory}
  {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}


theorem same_bytes (v : l.Valid) (h : Same n o l.out) : outputBytes o l.output = outputBytes n l.output := by
  apply Vector.ext
  intro i hi
  simp only [outputBytes,Vector.getElem_ofFn]
  exact congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _
    (h _ (Crypto.ARM64.Imported.caller_region_contains_offset _ v.output i hi)))

theorem rejection (answer : Answer l key sp d m n code) (bad : code ≠ 0#64) (room : code ≠ 1#64) :
    ∃ err, reference key l.msg = .error err := by
  cases keyValue : BlsSecretKey.reference key with
  | none => exact export_invalid keyValue l.msg
  | some k =>
    by_cases fits : l.fits
    · have h := answer.status.trans (adequate keyValue fits)
      cases msg : BlsHashToG2Point.reference l.msg DST with
      | error e => rw [export_failed keyValue msg];exact ⟨_,rfl⟩
      | ok p =>
        rw [BlsHashToG2Point.status,msg] at h
        exact (bad h).elim
    · exact (room (answer.status.trans (short keyValue (Nat.lt_of_not_le fits)))).elim

theorem Protection.publish (p : Protection l msg dst sc sp d) (v : Space l sp d)
    (answer : Answer l key sp d m n code)
    (same : ∀ q, sc.protected q → n.cells q = o.cells q) :
    Published l key sc sp d m o code := by
  have cells : Same n o l.out :=
    fun q hit => (same q (.inr ((p.writes q).mpr (.inr (.inl hit))))).symm
  have scratch : Same n o l.scratch :=
    fun q hit => (same q (.inr ((p.writes q).mpr (.inl hit)))).symm
  refine ⟨answer.status,?_,?_,fun h => answer.status.trans (invalid h),?_,rejection answer,
    fun bad => (answer.failure bad).trans cells,fun bad => (answer.early bad).trans scratch,?_,?_⟩
  · intro fits
    rw [answer.status]
    exact sufficient fits
  · intro valid small
    obtain ⟨k,h⟩ := Option.isSome_iff_exists.mp valid
    exact answer.status.trans (short h (Nat.lt_of_not_le small))
  · rw [same_bytes v.valid cells]
    exact answer.value
  · have word := scratch.word v.valid.scratch 0 v.valid.header
    simp only [BlsXmd.ARM64.addr,BitVec.add_zero] at word
    exact word.trans (answer.header v)
  · exact fun q held work out stack => (same q held).symm.trans (answer.frame q work out stack)

theorem Published.shared (r : Published l key sc sp d m o code) (p : Protection l msg dst sc sp d)
    (v : l.Valid) (q : Address) (h : sc.shared q) : o.cells q = m.cells q := by
  have no := mt (p.writes q).mpr (p.distinct q h)
  exact r.frame q (.inl h) (fun a => no (.inl (v.inside q a))) (fun a => no (.inr (.inl a)))
    (fun a => no (.inr (.inr a)))

#print axioms same_bytes
#print axioms rejection
#print axioms Protection.publish
#print axioms Published.shared

end Crypto.BlsSign
