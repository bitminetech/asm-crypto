import Proofs.Ed25519Sign.RISCV64Resources
import Proofs.Ed25519Hash.RISCV64Equal

namespace Crypto.Ed25519.Sign.RISCV64.Digest

open Crypto.RISCV64 (Addr CPU memoryEvent)
open Crypto.RISCV64.SailPort (RAMWindow Machine ScalarBoard StateAgrees)
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Contained Environment Run)
open Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid stackRegion_slice regionSlices_disjoint EncodedByteList)
open Crypto.Ed25519.FePow.RISCV64 (ByteArea)
open Crypto.ARM64.Imported (address_reconstruct)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText)
open Crypto.Ed25519.Hash.RISCV64 (NativeCall WrapperText UpdateText shaBase shaRegion ivBase initBase finalBase
  fullFrame prefixRegion lengthRegion digestRegion messageRegion wrapperRegion)
open Crypto.Reference (ByteList)
open Crypto.Keccak256 (byteLength)

set_option maxRecDepth 16000

inductive Slot where
  | nonce | challenge

def Slot.stage : Slot → Stage
  | .nonce => .nonceHash
  | .challenge => .challengeHash

def Slot.prefixOffset : Slot → Nat
  | .nonce => 32
  | .challenge => 64

def Slot.words : Slot → Nat
  | .nonce => 4
  | .challenge => 8

def Slot.output : Slot → Nat
  | .nonce => 128
  | .challenge => 192

def Slot.length : Slot → Nat
  | .nonce => 6480
  | .challenge => 6488

abbrev hashBase (base : Addr) := base + 928#64
abbrev countAddress (slot : Slot) (base : Addr) := base + BitVec.ofNat 64 slot.length
abbrev countRegion (slot : Slot) (base : Addr) : Region := ⟨countAddress slot base, 8⟩
abbrev msgRegion (root : CPU) (n : Nat) : Region := ⟨root.reg 11#5, n⟩

structure ABI (slot : Slot) (base : Addr) (root state : CPU) : Prop where
  pc : state.pc = hashBase base
  stack : state.reg 2#5 = root.reg 2#5 - 592#64
  prefixPtr : state.reg 10#5 = state.reg 2#5 + BitVec.ofNat 64 slot.prefixOffset
  count : state.reg 11#5 = countAddress slot base
  message : state.reg 12#5 = root.reg 11#5
  output : state.reg 13#5 = state.reg 2#5 + BitVec.ofNat 64 slot.output
  link : state.reg 1#5 = base + BitVec.ofNat 64 (stageSite slot.stage + 4)

structure Text (base : Addr) (s : CPU) where
  wrapper : WrapperText (hashBase base) s
  init : CallerText Crypto.SHA512SeedImage.RISCV64.init (initBase (hashBase base)) 82 s
  final : CallerText Crypto.SHA512CallerRebindImage.RISCV64.final (finalBase (hashBase base))
    (byteLength Crypto.SHA512CallerRebindImage.RISCV64.final + 2) s
  update : UpdateText (hashBase base) s
  sha : RAMWindow (shaBase (hashBase base)) 3032
  shaRead : ∀ p, (shaRegion (hashBase base)).Contains p → s.mem.canRead p 1 = true
  initial : ∀ j : Fin 64, s.mem.read8 (ivBase (hashBase base) + BitVec.ofNat 64 j.val) =
    Crypto.SHA512.RISCV64IV[j.val]!.toBitVec

structure Message (root s : CPU) (message : ByteList) (n : Nat) : Prop where
  ram : RAMWindow (root.reg 11#5) n
  aligned : (root.reg 11#5).toNat % 8 = 0
  layout : message.WellFormed
  fit : message.size ≤ n
  encoded : EncodedByteList s.mem (root.reg 11#5) message
  read : ∀ p, (msgRegion root n).Contains p → s.mem.canRead p 1 = true

structure Literals (base : Addr) (s : CPU) : Prop where
  ram : ∀ slot, RAMWindow (countAddress slot base) 8
  aligned : ∀ slot, (countAddress slot base).toNat % 8 = 0
  readable : ∀ slot, s.mem.canRead (countAddress slot base) 8 = true
  count : ∀ slot, s.mem.read64 (countAddress slot base) = BitVec.ofNat 64 (8 * slot.words)

structure Layout (base : Addr) (root : CPU) (scope : BorrowScope) (n : Nat) : Prop where
  baseAligned : base.toNat % 8 = 0
  stackFits : 1952 ≤ (root.reg 2#5).toNat
  stackAligned : (root.reg 2#5).toNat % 16 = 0
  owned : ∀ p, (rootFrame root).Contains p → scope.exclusive p
  literals : ∀ slot p, (countRegion slot base).Contains p → scope.shared p
  message : ∀ p, (msgRegion root n).Contains p → scope.shared p
  wrapper : ∀ p, (wrapperRegion (hashBase base)).Contains p → scope.shared p
  sha : ∀ p, (shaRegion (hashBase base)).Contains p → scope.shared p
  separate : ∀ p, scope.shared p → scope.exclusive p → False

theorem childABI {slot base root before out}
    (cursor : Cursor base root before (stageStart slot.stage))
    (entry : ChildEntry slot.stage base before out) : ABI slot base root out := by
  have a0 := congrArg Prod.fst entry.args
  have a1 := congrArg (fun p => p.2.1) entry.args
  have a2 := congrArg (fun p => p.2.2.1) entry.args
  have a3 := congrArg (fun p => p.2.2.2) entry.args
  refine ⟨?_, entry.stack.trans cursor.stack, ?_, ?_, ?_, ?_, entry.link⟩
  · cases slot <;> exact entry.pc
  · cases slot <;> simpa only [arguments, Slot.stage, stageArguments, Slot.prefixOffset, entry.stack, show before.reg 2 = before.reg 2#5 from rfl] using a0
  · cases slot <;> simpa only [arguments, Slot.stage, stageArguments, countAddress, Slot.length,
      cursor.modulus, show before.reg 18 = before.reg 18#5 from rfl, BitVec.add_assoc] using a1
  · cases slot <;> simpa only [arguments, Slot.stage, stageArguments, cursor.message, show before.reg 8 = before.reg 8#5 from rfl] using a2
  · cases slot <;> simpa only [arguments, Slot.stage, stageArguments, Slot.output, entry.stack, show before.reg 2 = before.reg 2#5 from rfl] using a3

theorem Slot.prefixWidth (slot : Slot) : 8 * slot.words = slot.prefixOffset := by cases slot <;> decide

theorem geometry {slot base root state} (args : ABI slot base root state) (n : Nat) :
    fullFrame state = regionSlice (rootFrame root) 80 1280 ∧
      prefixRegion state slot.words = regionSlice (rootFrame root) (1360 + slot.prefixOffset) slot.prefixOffset ∧
      lengthRegion state = countRegion slot base ∧ messageRegion state n = msgRegion root n ∧
      digestRegion state = regionSlice (rootFrame root) (1360 + slot.output) 64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold fullFrame
    rw [args.stack, frameSlice root 80 1280 (by decide), BitVec.sub_sub]
    rfl
  · unfold prefixRegion
    rw [args.prefixPtr, args.stack, slot.prefixWidth]
    cases slot <;> rw [frameSlice root _ _ (by decide)] <;> congr 1 <;> simp only [Slot.prefixOffset, Slot.output] <;> bv_omega
  · simp only [lengthRegion, args.count]
  · simp only [messageRegion, args.message]
  · unfold digestRegion
    rw [args.output, args.stack]
    cases slot <;> rw [frameSlice root _ _ (by decide)] <;> congr 1 <;> simp only [Slot.prefixOffset, Slot.output] <;> bv_omega

private theorem delta_lt {r : Region} {p : Addr} (held : r.Contains p) : (p - r.base).toNat < r.bytes := by
  rw [BitVec.toNat_sub_of_le held.1]
  have lower : r.base.toNat ≤ p.toNat := held.1
  have bound := held.2
  change p.toNat < r.base.toNat + r.bytes at bound
  omega

private theorem readByte {s : CPU} {p addr n} (area : ByteArea s addr n)
    (h : (⟨addr, n⟩ : Region).Contains p) : s.mem.canRead p 1 = true :=
  (congrArg (fun q => s.mem.canRead q 1) (address_reconstruct addr p)).symm.trans (area.read _ (delta_lt h))

private theorem writeByte {s : CPU} {p addr n} (area : ByteArea s addr n)
    (h : (⟨addr, n⟩ : Region).Contains p) : s.mem.canWrite p 1 = true :=
  (congrArg (fun q => s.mem.canWrite q 1) (address_reconstruct addr p)).symm.trans (area.write _ (delta_lt h))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
def admit {slot base root scope s n} (layout : Layout base root scope n) (abi : ABI slot base root s)
    (frame : ByteArea s (rootFrame root).base 1952) (text : Text base s) (lits : Literals base s)
    (message : ByteList) (descriptor : Message root s message n)
    (pfx : ByteArray) (size : pfx.size = 8 * slot.words)
    (value : ∀ j : Fin pfx.size, s.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 j.val) = pfx[j.val]!.toBitVec)
    (bound : 64 + message.bytes.size < 2^64) : NativeCall (hashBase base) := by
  have full := (geometry abi n).1
  have pref := (geometry abi n).2.1
  have len := (geometry abi n).2.2.1
  have msg := (geometry abi n).2.2.2.1
  have dst := (geometry abi n).2.2.2.2
  have fitOut : 1360 + slot.output + 64 ≤ 1952 := by cases slot <;> decide
  have fitPfx : 1360 + slot.prefixOffset + slot.prefixOffset ≤ 1952 := by cases slot <;> decide
  have owned {off n p} (fit : off + n ≤ 1952) (h : (regionSlice (rootFrame root) off n).Contains p) :=
    layout.owned p (Crypto.HMACSHA256.regionSlice_inside _ _ _ frame.ram.noWrap fit p h)
  have stackArea : ByteArea s (fullFrame s).base 1280 := by
    rw [full]
    exact frame.slice 80 1280 (by decide) (by decide) (by decide)
  have prefixArea : ByteArea s (s.reg 10#5) slot.prefixOffset := by
    rw [← show (prefixRegion s slot.words).base = s.reg 10#5 from rfl, pref]
    exact frame.slice (1360 + slot.prefixOffset) slot.prefixOffset fitPfx (by cases slot <;> decide) (by cases slot <;> decide)
  have digestArea : ByteArea s (digestRegion s).base 64 := by
    rw [dst]
    exact frame.slice (1360 + slot.output) 64 fitOut (by cases slot <;> decide) (by decide)
  have fixed {r : Region} (shared : ∀ p, r.Contains p → scope.shared p) :
      (fullFrame s).Disjoint r ∧ (digestRegion s).Disjoint r := by
    refine ⟨fun p h => layout.separate p (shared p h.2) (owned (by decide : 80 + 1280 ≤ 1952) (full ▸ h.1)),
      fun p h => layout.separate p (shared p h.2) (owned fitOut (dst ▸ h.1))⟩
  have lenSep := fixed (r := lengthRegion s) (fun p h => layout.literals slot p (len ▸ h))
  have msgSep := fixed (r := messageRegion s n) (fun p h => layout.message p (msg ▸ h))
  have wrapSep := fixed layout.wrapper
  have shaSep := fixed layout.sha
  have spNat : (s.reg 2#5).toNat = (root.reg 2#5).toNat - 592 := by
    rw [abi.stack, BitVec.toNat_sub_of_le (show (592#64 : Addr).toNat ≤ (root.reg 2#5).toNat from (by decide : 592 ≤ 1952).trans layout.stackFits)]
    rfl
  refine ⟨s, slot.words, pfx, message, n, abi.pc, Crypto.Poly1305.RISCV64.aligned_add _ _ layout.baseAligned (by decide),
    text.wrapper, text.init, text.final, text.update, text.sha, text.shaRead, text.initial,
    by rw [spNat]; have := layout.stackFits; have := layout.stackAligned; omega,
    stackArea.ram, fun _ hit => readByte stackArea hit, fun _ hit => writeByte stackArea hit,
    slot.prefixWidth.symm ▸ prefixArea.ram, prefixArea.aligned, ?_, size, value,
    by cases slot <;> simp [Slot.words], abi.count.symm ▸ lits.ram slot, abi.count.symm ▸ lits.aligned slot,
    abi.count.symm ▸ lits.readable slot, abi.count.symm ▸ lits.count slot,
    abi.message.symm ▸ descriptor.ram, abi.message.symm ▸ descriptor.aligned, descriptor.layout, descriptor.fit,
    abi.message.symm ▸ descriptor.encoded, fun p hit => descriptor.read p (msg ▸ hit), digestArea.ram,
    fun _ hit => writeByte digestArea hit, ?_, ?_, lenSep.1, msgSep.1, wrapSep.1, shaSep.1,
    ?_, lenSep.2, msgSep.2, wrapSep.2, shaSep.2, ?_, ?_⟩
  · intro j fit
    have granted := (prefixArea.readWord (8 * j) (by rw [← slot.prefixWidth]; omega) (by omega)).1
    simp only [Crypto.RISCV64.Access.permitted, Crypto.RISCV64.Width.bytes, Bool.and_eq_true] at granted
    exact granted.2
  · rw [dst, full]
    exact fun p h => regionSlices_disjoint _ 80 1280 _ _ frame.ram.noWrap
      (by cases slot <;> decide) fitOut p ⟨h.2, h.1⟩
  · rw [full, pref]
    exact regionSlices_disjoint _ 80 1280 _ _ frame.ram.noWrap (by cases slot <;> decide) fitPfx
  · rw [dst, pref]
    exact fun p h => regionSlices_disjoint _ _ _ _ _ frame.ram.noWrap
      (by cases slot <;> decide) fitOut p ⟨h.2, h.1⟩
  · rw [size, slot.prefixWidth]
    cases slot <;> simp only [Slot.prefixOffset] <;> omega
  · rw [abi.link]
    exact evenAddress base layout.baseAligned _ (by cases slot <;> decide)

theorem contained {slot base root scope s n} (layout : Layout base root scope n) (abi : ABI slot base root s)
    (frame : ByteArea s (rootFrame root).base 1952) :
    Contained (⟨fun p => (prefixRegion s slot.words).Contains p ∨ (lengthRegion s).Contains p ∨
      (messageRegion s n).Contains p ∨ (wrapperRegion (hashBase base)).Contains p ∨
        (shaRegion (hashBase base)).Contains p,
      fun p => (fullFrame s).Contains p ∨ (digestRegion s).Contains p⟩ : BorrowScope) scope := by
  obtain ⟨scratch, prefixSlot, countSlot, msg, output⟩ := geometry abi n
  have inRoot {p off len} (fit : off + len ≤ 1952) (h : (regionSlice (rootFrame root) off len).Contains p) :
      scope.exclusive p := layout.owned p (Crypto.HMACSHA256.regionSlice_inside _ _ _ frame.ram.noWrap fit p h)
  have writable (p : Addr) (h : (fullFrame s).Contains p ∨ (digestRegion s).Contains p) : scope.exclusive p := by
    rcases h with h | h
    · exact inRoot (by decide : 80 + 1280 ≤ 1952) (scratch ▸ h)
    · exact inRoot (by cases slot <;> decide : 1360 + slot.output + 64 ≤ 1952) (output ▸ h)
  refine ⟨?_, writable⟩
  intro p h
  rcases h with (h | h | h | h | h) | h
  · exact .inr (inRoot (by cases slot <;> decide : 1360 + slot.prefixOffset + slot.prefixOffset ≤ 1952) (prefixSlot ▸ h))
  · exact .inl (layout.literals slot p (countSlot ▸ h))
  · exact .inl (layout.message p (msg ▸ h))
  · exact .inl (layout.wrapper p h)
  · exact .inl (layout.sha p h)
  · exact .inr (writable p h)

open Crypto.Ed25519.Hash.RISCV64 (PublicCall ScheduledResult hash_scheduled_matched)

theorem paired {base scopeA scopeB} (a b : NativeCall (hashBase base))
    (same : PublicCall a.closeCall.toStreamingCall b.closeCall.toStreamingCall)
    (insideA : Contained a.scope scopeA) (insideB : Contained b.scope scopeB)
    (envA : Environment scopeA) (envB : Environment scopeB) (tickA tickB : Nat)
    (m n : Machine) (boardA : ScalarBoard m) (boardB : ScalarBoard n)
    (stateA : StateAgrees m a.cpu) (stateB : StateAgrees n b.cpu) :
    ∃ events nextA nextB u v,
      Run envA tickA m a.cpu events nextA u ∧ Run envB tickB n b.cpu events nextB v ∧
      ScheduledResult a m nextA u ∧ ScheduledResult b n nextB v ∧
      Owned a.scope events ∧ Owned b.scope events ∧
      events.length ≤ 20000 * a.message.bytes.size + 1365600 := by
  let l := insideA.environment envA tickA
  let r := insideB.environment envB tickB
  obtain ⟨events, nextA, nextB, u, v, ranA, ranB, valueA, valueB, ownA, ownB, count⟩ :=
    hash_scheduled_matched a b same l.schedule r.schedule 0 0 m n boardA boardB stateA stateB
  exact ⟨events, nextA, nextB, u, v,
    by simpa only [Nat.add_zero] using insideA.embed envA tickA ranA,
    by simpa only [Nat.add_zero] using insideB.embed envB tickB ranB,
    valueA, valueB, ownA, ownB, count⟩

#print axioms paired
#print axioms admit

end Crypto.Ed25519.Sign.RISCV64.Digest
