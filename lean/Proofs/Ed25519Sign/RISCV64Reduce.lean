import Proofs.Ed25519Sign.RISCV64ReduceSchedule

namespace Crypto.Ed25519.Sign.RISCV64.Reduce

open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.SailPort
open Crypto.Baseline
open Crypto.Ed25519.ScalarReduce.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText)
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Contained)
open Crypto.Ed25519.FePow.RISCV64 (ByteArea)
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint stackRegion_slice)
open Crypto.ARM64.Imported (address_reconstruct caller_region_contains_offset)

set_option maxRecDepth 16000
set_option maxHeartbeats 3500000

inductive Slot where
  | nonce | challenge

def Slot.stage : Slot → Stage
  | .nonce => .nonceReduce
  | .challenge => .challengeReduce

def Slot.input : Slot → Nat
  | .nonce => 1488
  | .challenge => 1552

def Slot.output : Slot → Nat
  | .nonce => 1616
  | .challenge => 1648

abbrev reduceBase (base : Addr) := base + 1056#64

structure ABI (slot : Slot) (base : Addr) (root s : CPU) : Prop where
  pc : s.pc = reduceBase base
  stack : s.reg 2#5 = root.reg 2#5 - 592#64
  input : s.reg 10#5 = root.reg 2#5 - 1952#64 + BitVec.ofNat 64 slot.input
  output : s.reg 11#5 = root.reg 2#5 - 1952#64 + BitVec.ofNat 64 slot.output
  returns : s.reg 1#5 = base + BitVec.ofNat 64 (stageSite slot.stage + 4)

theorem childABI {slot base root before s}
    (cursor : Cursor base root before (stageStart slot.stage))
    (call : ChildEntry slot.stage base before s) : ABI slot base root s := by
  have a := congrArg Prod.fst call.args
  have b := congrArg (fun x => x.2.1) call.args
  refine ⟨?_, call.stack.trans cursor.stack, ?_, ?_, call.link⟩
  · cases slot <;> exact call.pc
  · cases slot <;> simp only [arguments, Slot.stage, stageArguments, Slot.input, cursor.stack,
      show before.reg 2 = before.reg 2#5 from rfl, show s.reg 10 = s.reg 10#5 from rfl] at a ⊢ <;> rw [a] <;> bv_omega
  · cases slot <;> simp only [arguments, Slot.stage, stageArguments, Slot.output, cursor.stack,
      show before.reg 2 = before.reg 2#5 from rfl, show s.reg 11 = s.reg 11#5 from rfl] at b ⊢ <;> rw [b] <;> bv_omega

structure Input (base : Addr) (root : CPU) (scope : BorrowScope) where
  text : ∀ t : Text, CallerText t.bytes (t.address (reduceBase base)) (t.region (reduceBase base)).bytes root
  textShared : ∀ (t : Text) p, (t.region (reduceBase base)).Contains p → scope.shared p
  poolRAM : RAMWindow (poolRegion (reduceBase base)).base 136
  poolRead : ∀ p, (poolRegion (reduceBase base)).Contains p → root.mem.canRead p 1 = true
  poolShared : ∀ p, (poolRegion (reduceBase base)).Contains p → scope.shared p
  poolWords : ∀ i : Fin 17, root.mem.read64 ((poolRegion (reduceBase base)).base + BitVec.ofNat 64 (8 * i.val)) =
    BitVec.ofNat 64 Crypto.Ed25519.ScalarReduce.modulusWords[i.val]!

theorem geometry {slot base root s} (abi : ABI slot base root s) :
    stackRegion s = regionSlice (rootFrame root) 1088 272 ∧
      inputRegion s = regionSlice (rootFrame root) slot.input 64 ∧
      outputRegion s = regionSlice (rootFrame root) slot.output 32 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold stackRegion Crypto.HMACSHA256.stackRegion
    rw [show s.reg 2 = s.reg 2#5 from rfl, abi.stack]
    congr 1
    unfold rootFrame frameBase
    bv_omega
  · unfold inputRegion
    rw [show s.reg 10 = s.reg 10#5 from rfl, abi.input]
    rfl
  · unfold outputRegion
    rw [show s.reg 11 = s.reg 11#5 from rfl, abi.output]
    rfl

theorem byteRAM {r : Region} {p} (ram : RAMWindow r.base r.bytes) (hit : r.Contains p) : RAMWindow p 1 := by
  refine ⟨ram.1.trans hit.1, ?_⟩
  have hi := hit.2
  have upper := ram.2
  change p.toNat < r.base.toNat + r.bytes at hi
  omega

private theorem delta {r : Region} {p} (h : r.Contains p) : (p - r.base).toNat < r.bytes := by
  rw [BitVec.toNat_sub_of_le h.1]
  have hi := h.2
  change p.toNat < r.base.toNat + r.bytes at hi
  have lo := h.1
  omega

private theorem reads {s : CPU} {p addr n} (area : ByteArea s addr n)
    (hit : (⟨addr, n⟩ : Region).Contains p) : s.mem.canRead p 1 = true :=
  (congrArg (fun q => s.mem.canRead q 1) (address_reconstruct addr p)).symm.trans (area.read _ (delta hit))

private theorem writes {s : CPU} {p addr n} (area : ByteArea s addr n)
    (hit : (⟨addr, n⟩ : Region).Contains p) : s.mem.canWrite p 1 = true :=
  (congrArg (fun q => s.mem.canWrite q 1) (address_reconstruct addr p)).symm.trans (area.write _ (delta hit))

def Input.admit {base root scope} {entry : Entry base root scope} {env tick events m s slot}
    (input : Input base root scope) (pre : Progress entry env tick events m s)
    (abi : ABI slot base root s) : Invocation (reduceBase base) := by
  have scratch := (geometry abi).1
  have source := (geometry abi).2.1
  have dest := (geometry abi).2.2
  let frame := (entry.layout.advance pre.ran pre.owned).stack
  let stack : ByteArea s (stackRegion s).base 272 := scratch.symm ▸ frame.slice 1088 272 (by decide) (by decide) (by decide)
  let src : ByteArea s (inputRegion s).base 64 := source.symm ▸
    frame.slice slot.input 64 (by cases slot <;> decide) (by cases slot <;> decide) (by decide)
  let dst : ByteArea s (outputRegion s).base 32 := dest.symm ▸
    frame.slice slot.output 32 (by cases slot <;> decide) (by cases slot <;> decide) (by decide)
  have apart := entry.layout.expand.separate
  let texts (t : Text) := advanceText pre.ran pre.owned apart (input.text t) (input.textShared t)
  have poolWords (i : Fin 17) :
      s.mem.read64 ((poolRegion (reduceBase base)).base + BitVec.ofNat 64 (8 * i.val)) =
        BitVec.ofNat 64 Crypto.Ed25519.ScalarReduce.modulusWords[i.val]! := by
    refine (Crypto.HMACSHA256.ARM64.read64_eq_of_cells _ ?_).trans (input.poolWords i)
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hit := caller_region_contains_offset (poolRegion (reduceBase base)) input.poolRAM.noWrap
      (8 * i.val + j.val) (by change 8 * i.val + j.val < 136; have := i.isLt; have := j.isLt; omega)
    exact pre.ran.keepsShared pre.owned apart (input.poolShared _ hit)
  have excludes {p : Addr} {r : Region} {off len : Nat} (shared : ∀ p, r.Contains p → scope.shared p)
      (fit : off + len ≤ 1952) (write : (regionSlice (rootFrame root) off len).Contains p)
      (read : r.Contains p) : False := apart p (shared p read) (entry.layout.expand.inside fit write)
  have inAlign (offset : Addr) (bound : offset.toNat % 2 = 0) :
      (base + offset).toNat % 2 = 0 := by
    have even := evenAddress base entry.layout.expand.baseAligned offset.toNat bound
    simpa using even
  refine ⟨s, abi.pc, (fun t => (texts t).loaded), (fun t => (texts t).ram.noWrap),
    (fun t => (texts t).exec), inAlign 1056 (by decide), ⟨input.poolRAM.noWrap, ?_⟩, poolWords,
    ⟨src.ram.noWrap, fun _ h => reads src h⟩, ⟨stack.ram.noWrap, fun _ h => reads stack h⟩,
    dst.ram.noWrap, ?_, (fun _ h => writes stack h), (fun _ h => writes dst h), ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, src.aligned, dst.aligned, ?_⟩
  · intro p h
    exact pre.ran.keepsReadable (.inl (input.poolShared p h)) (input.poolRead p h)
  · rw [source, dest]
    exact regionSlices_disjoint (rootFrame root) slot.input 64 slot.output 32 frame.ram.noWrap
      (by cases slot <;> decide) (by change _ ≤ 1952; cases slot <;> decide)
  · rw [scratch, source]
    exact regionSlices_disjoint (rootFrame root) 1088 272 slot.input 64 frame.ram.noWrap
      (by cases slot <;> decide) (by change _ ≤ 1952; cases slot <;> decide)
  · rw [scratch, dest]
    exact regionSlices_disjoint (rootFrame root) 1088 272 slot.output 32 frame.ram.noWrap
      (by cases slot <;> decide) (by change _ ≤ 1952; cases slot <;> decide)
  · rw [scratch]
    exact fun p h => excludes input.poolShared (by decide) h.1 h.2
  · rw [dest]
    exact fun p h => excludes input.poolShared (by cases slot <;> decide) h.1 h.2
  · intro t
    rw [scratch]
    exact fun p h => excludes (input.textShared t) (by decide) h.1 h.2
  · intro t
    rw [dest]
    exact fun p h => excludes (input.textShared t) (by cases slot <;> decide) h.1 h.2
  · change (s.reg 2#5).toNat % 16 = 0
    rw [abi.stack, BitVec.toNat_sub_of_le (show (592#64 : Addr).toNat ≤ (root.reg 2#5).toNat from
      (by decide : 592 ≤ 1952).trans entry.layout.expand.stackFits)]
    change ((root.reg 2#5).toNat - 592) % 16 = 0
    have := entry.layout.expand.stackAligned
    have := entry.layout.expand.stackFits
    omega
  · change (s.reg 1#5).toNat % 2 = 0
    rw [abi.returns]
    exact evenAddress base entry.layout.expand.baseAligned _ (by cases slot <;> decide)
  · change (base + 1056#64 + 0x1428#64).toNat % 8 = 0
    rw [BitVec.add_assoc]
    exact Crypto.Poly1305.RISCV64.aligned_add _ _ entry.layout.expand.baseAligned (by decide)

theorem Input.contained {base root scope slot s} (input : Input base root scope)
    (layout : RootLayout base root scope) (abi : ABI slot base root s) :
    Contained (scopeAt (reduceBase base) s) scope := by
  obtain ⟨scratch, source, dest⟩ := geometry abi
  have writes (p : Addr) (h : (scopeAt (reduceBase base) s).exclusive p) : scope.exclusive p := by
    rcases h with h | h
    · exact layout.expand.inside (by decide : 1088 + 272 ≤ 1952) (scratch ▸ h)
    · exact layout.expand.inside (by cases slot <;> decide : slot.output + 32 ≤ 1952) (dest ▸ h)
  refine ⟨?_, writes⟩
  intro p h
  rcases h with (⟨txt, h⟩ | h | ⟨h, _⟩) | h
  · exact .inl (input.textShared txt p h)
  · exact .inl (input.poolShared p h)
  · exact .inr (layout.expand.inside (by cases slot <;> decide : slot.input + 64 ≤ 1952) (source ▸ h))
  · exact .inr (writes p h)

theorem Input.placement {base root scope slot s} (input : Input base root scope)
    (layout : RootLayout base root scope) (abi : ABI slot base root s)
    (held : HoldsText (reduceBase base) (scopeAt (reduceBase base) s)) :
    SailPlacement (reduceBase base) (scopeAt (reduceBase base) s) := by
  obtain ⟨scratch, source, dest⟩ := geometry abi
  have ram := layout.expand.stack
  refine ⟨held, (fun txt => (input.text txt).ram), ?_⟩
  intro p hit
  rcases hit with (⟨txt, h⟩ | h | ⟨h, _⟩) | h | h
  · exact byteRAM (r := txt.region (reduceBase base)) (input.text txt).ram h
  · exact byteRAM (r := poolRegion (reduceBase base)) input.poolRAM h
  · exact byteRAM (r := regionSlice (rootFrame root) slot.input 64)
      (ram.offset (k := slot.input) (size := 64) (by cases slot <;> decide) (by decide)) (source ▸ h)
  · exact byteRAM (r := regionSlice (rootFrame root) 1088 272)
      (ram.offset (k := 1088) (size := 272) (by decide) (by decide)) (scratch ▸ h)
  · exact byteRAM (r := regionSlice (rootFrame root) slot.output 32)
      (ram.offset (k := slot.output) (size := 32) (by cases slot <;> decide) (by decide)) (dest ▸ h)

#print axioms Input.contained
#print axioms Input.placement
#print axioms Input.admit

end Crypto.Ed25519.Sign.RISCV64.Reduce
