import Proofs.Ed25519Verify.X86HashAdmission

namespace Crypto.Ed25519.Verify.X86_64

open X86 Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.X86_64 (Event savedReg)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside stackRegion_valid)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Ed25519.Sign.X86_64 (Replay LinkProfile)
open Crypto.Ed25519.Sign.X86_64.Digest (Message)
open Crypto.Ed25519.Hash.X86_64 (NativeCall hash_native_matched localGrants HashResult
  SamePublic hashCode ownedCode openingFrame outputRegion)
open Crypto.Reference.Ed25519HashRFC (reference)

structure HashStage (profile : LinkProfile) (base : Val) (scope : BorrowScope)
    (root before child : Cpu) (physical : Authority) where
  frameInput : FrameInput scope root physical
  call : EnteredStage .hash base before child
  outerSP : before.regs.get .rsp = root.regs.get .rsp - 664#64
  returnCanon : canonical (Stage.hash.continuation base) = true
  text : HashText profile base scope physical child
  message : ByteList
  extent : Nat
  msg : Message scope physical child (before.regs.get .rbp) message extent
  prefixData : ByteArray
  prefixSize : prefixData.size = 64
  prefixBytes : ∀ i : Fin prefixData.size, child.mem.read
    (child.regs.get .rdi + BitVec.ofNat 64 i.val) = prefixData[i.val]!.toBitVec
  total : prefixData.size + message.bytes.size < 2^64

def HashStage.native {profile base scope root before child physical}
    (ready : HashStage profile base scope root before child physical) : NativeCall profile (hashBase base) :=
  hashCall ready.frameInput ready.call ready.outerSP ready.returnCanon ready.text ready.message ready.extent
    ready.msg ready.prefixData ready.prefixSize ready.prefixBytes ready.total

theorem HashStage.scopeRefines {profile base scope root before child physical}
    (ready : HashStage profile base scope root before child physical) :
    (∀ p, ready.native.scope.protected p → scope.protected p) ∧
    (∀ p, ready.native.scope.exclusive p → scope.exclusive p) := by
  have frValid : (frame root).Valid := stackRegion_valid _ _ ready.frameInput.space
  have slice (off n : Nat) (fits : off + n ≤ (frame root).bytes) (p : Val)
      (hit : (regionSlice (frame root) off n).Contains p) : scope.exclusive p :=
    ready.frameInput.own p (regionSlice_inside _ _ _ frValid fits p hit)
  have g := hashRegions ready.call ready.outerSP
  have wr (p : Val) (h : ready.native.scope.exclusive p) : scope.exclusive p := by
    change (openingFrame child).Contains p ∨ (outputRegion child).Contains p at h
    rcases h with stk | out
    · exact slice 64 1104 (by change _ ≤ 1840; decide) p (g.1 ▸ stk)
    · exact slice 1560 64 (by change _ ≤ 1840; decide) p (g.2.2.2.2 ▸ out)
  refine ⟨?_, wr⟩
  intro p h
  rcases h with (pref | count | msg | link | wrapper | sha) | writable
  · exact .inr (slice 1656 64 (by change _ ≤ 1840; decide) p (g.2.2.1 ▸ pref))
  · exact .inl (ready.text.countOwned p (g.2.2.2.1 ▸ count))
  · have addr : child.regs.get .rdx = before.regs.get .rbp := congrArg (fun a => a.2.2.1) ready.call.args
    exact .inl (ready.msg.owned p (addr ▸ msg))
  · exact .inr (slice 1168 8 (by change _ ≤ 1840; decide) p (g.2.1 ▸ link))
  · exact .inl (ready.text.wrapper.owned p wrapper)
  · exact .inl (ready.text.shaOwned p sha)
  · exact .inr (wr p writable)

structure HashCompleted {profile base scope root before child physical}
    (ready : HashStage profile base scope root before child physical) (out : Cpu) : Prop where
  live : out.ms = none
  pc : out.rip = Stage.hash.continuation base
  stack : out.regs.get .rsp = before.regs.get .rsp
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = before.regs.get (savedReg i)
  digest : ∀ i : Fin 64, out.mem.read (before.regs.get .rsp + 384#64 + BitVec.ofNat 64 i.val) =
    (reference ready.prefixData ready.message.bytes).2[i.val].toBitVec
  frame : ∀ p, ¬(regionSlice (frame root) 64 1104).Contains p →
    ¬(regionSlice (frame root) 1560 64).Contains p → out.mem.read p = child.mem.read p

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
private theorem hashReplay {profile base scope root before child physical}
    (ready : HashStage profile base scope root before child physical)
    {events out}
    (run : Crypto.Ed25519.Hash.X86_64.Replay profile (hashBase base)
      (localGrants profile (hashBase base) child 8 ready.extent physical) child events out)
    (result : HashResult child out ready.prefixData ready.message.bytes) :
    Replay scope child events out ∧ HashCompleted ready out := by
  have refineScope := ready.scopeRefines
  have inner := localGrants.scoped profile (hashBase base) child 8 ready.extent physical
  have auth : ScopedAuthority scope (localGrants profile (hashBase base) child 8 ready.extent physical) :=
    ⟨fun p h => refineScope.1 p (inner.read p h), fun p h => refineScope.2 p (inner.write p h),
      fun p h => refineScope.1 p (inner.exec p h)⟩
  have code (r) : ownedCode profile (hashBase base) scope r := by
    have own : ownedCode profile (hashBase base) ready.native.scope r :=
      hashCode ready.native.stream.wrapperValid ready.native.stream.initLink.imageValid r
    cases r <;> exact fun j fit => refineScope.1 _ (own j fit)
  have g := hashRegions ready.call ready.outerSP
  refine ⟨Replay.ofHash run auth code, ⟨result.live, result.returnPC.trans ready.call.link, ?_,
    fun i => (result.saved i).trans (ready.call.saved i), ?_, ?_⟩⟩
  · rw [result.stack, ready.call.sp, BitVec.sub_add_cancel]
  · intro i
    have addr : child.regs.get .rcx = before.regs.get .rsp + 384#64 :=
      congrArg (fun a => a.2.2.2) ready.call.args
    rw [← addr]
    exact result.digest i
  · intro p work dest
    exact run.frame p (fun e hit write =>
      ((run.borrowed inner e hit).2.1 p write).elim (fun h => work (g.1 ▸ h))
        (fun h => dest (g.2.2.2.2 ▸ h)))

set_option maxRecDepth 12000 in
theorem hash_pair {profile base scope root other s t u v left right}
    (a : HashStage profile base scope root s u left)
    (b : HashStage profile base scope other t v right)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (descriptor : s.regs.get .rbp = t.regs.get .rbp)
    (offset : a.message.offset = b.message.offset) (length : a.message.bytes.size = b.message.bytes.size) :
    ∃ l r events, Replay scope u events l ∧ Replay scope v events r ∧
      events.length ≤ 13000 * a.message.bytes.size + 930000 ∧ HashCompleted a l ∧ HashCompleted b r := by
  have sameArgs : X86_64.args u = X86_64.args v := by
    rw [a.call.args, b.call.args]
    simp only [Stage.args, sp, descriptor]
  have common : SamePublic a.native b.native :=
    ⟨rfl, a.call.sp.trans (sp ▸ b.call.sp.symm), a.call.link.trans b.call.link.symm,
      congrArg Prod.fst sameArgs, congrArg (fun a => a.2.1) sameArgs,
      congrArg (fun a => a.2.2.1) sameArgs, congrArg (fun a => a.2.2.2) sameArgs, offset, length⟩
  obtain ⟨events, l, r, runA, runB, resultA, resultB, bound⟩ :=
    hash_native_matched a.native b.native common
  have aa := hashReplay a runA resultA
  have bb := hashReplay b runB resultB
  exact ⟨l, r, events, aa.1, bb.1, bound, aa.2, bb.2⟩

end Crypto.Ed25519.Verify.X86_64
