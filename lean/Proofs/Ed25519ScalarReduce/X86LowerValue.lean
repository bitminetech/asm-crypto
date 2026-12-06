import Proofs.Ed25519ScalarReduce.X86LowerRun

namespace Crypto.Ed25519.ScalarReduce.X86_64

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.Ed25519.ScalarReduce.ARM64 (modulusLimbs order_words radix_squared_words)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (store64_outside)
open Crypto.P256.ModMul (radix referenceBytes)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)

private theorem push_keeps (site : Site) (base : Val) (s : Cpu) (p : Val)
    (safe : 8 ≤ (p - (s.regs.get .rsp - 8#64)).toNat) :
    (site.called base s).mem.read p = s.mem.read p := by
  rw [(site.call_state base s).2.2.1]
  exact store64_outside s.mem _ _ p safe

theorem Invocation.slot_keeps_call {base : Val} (call : Invocation base) (site : Site) (s : Cpu)
    (sp : s.regs.get .rsp = (snapshotRegion call.cpu).base) (off : Nat) (past : 56 ≤ off) (fits : off + 32 ≤ 240)
    (p : Val) (here : (regionSlice (scratchRegion call.cpu) off 32).Contains p) :
    (site.called base s).mem.read p = s.mem.read p := by
  let link := regionSlice (scratchRegion call.cpu) 48 8
  have valid : link.Valid := regionSlice_valid _ 48 8 call.scratch.extent (by change 56 ≤ 240; decide)
  have around : ¬ link.Contains p := fun hits =>
    regionSlices_disjoint _ 48 8 off 32 call.scratch.extent past fits p ⟨hits, here⟩
  have safe := caller_outside_delta _ valid p around
  have address : link.base = s.regs.get .rsp - 8#64 := by
    rw [sp]
    change call.cpu.regs.get .rsp - 240#64 + 48#64 = call.cpu.regs.get .rsp - 184#64 - 8#64
    bv_omega
  rw [address] at safe
  exact push_keeps site base s p safe

theorem Invocation.lower_snapshot_word {base : Val} (call : Invocation base) (i : Fin 8) :
    (lowerEntry base call.cpu).mem.readSize .q ((snapshotRegion call.cpu).base + BitVec.ofNat 64 (8 * i.val)) =
      call.cpu.mem.readSize .q (call.cpu.regs.get .rdi + BitVec.ofNat 64 (8 * i.val)) := by
  let s := beforeFirst call.cpu
  let child := lowerEntry base call.cpu
  let word := (snapshotRegion call.cpu).base + BitVec.ofNat 64 (8 * i.val)
  have args := call.first_arguments
  have link := call.lower_geometry.link
  have linkValid : (ScalarMul.X86_64.linkRegion child).Valid := by
    rw [link]
    exact regionSlice_valid _ 48 8 call.scratch.extent (by change 56 ≤ 240; decide)
  have snapValid : (snapshotRegion call.cpu).Valid := by
    rw [snapshot_slice]
    exact regionSlice_valid _ 56 64 call.scratch.extent (by change 120 ≤ 240; decide)
  have separation : (ScalarMul.X86_64.linkRegion child).Disjoint (snapshotRegion call.cpu) := by
    rw [link, snapshot_slice]
    exact regionSlices_disjoint _ 48 8 56 64 call.scratch.extent (by decide) (by change 120 ≤ 240; decide)
  have keep : child.mem.readSize .q word = s.mem.readSize .q word := by
    apply Mem.readN_congr
    intro j fits
    have inSnap : (snapshotRegion call.cpu).Contains (word + BitVec.ofNat 64 j) := by
      unfold word
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ snapValid _ (by
        change 8 * i.val + j < 64
        have bound := i.isLt
        change j < 8 at fits
        omega)
    have apart := caller_outside_delta _ linkValid _ (fun hit => separation _ ⟨hit, inSnap⟩)
    have linkAddr : (ScalarMul.X86_64.linkRegion child).base = s.regs.get .rsp - 8#64 :=
      (Site.lowerProduct.call_state base s).1
    rw [linkAddr] at apart
    change child.mem.read (word + BitVec.ofNat 64 j) = s.mem.read (word + BitVec.ofNat 64 j)
    rw [(Site.lowerProduct.call_state base s).2.2.1]
    exact store64_outside s.mem _ _ _ apart
  refine keep.trans ?_
  change s.mem.readSize .q word = _
  rw [args.2.2.2.2.2.2.2.2.1]
  exact call.snapshots_exact i

private theorem word_zero (m : Mem) (p : Val) : m.readSize .q (p + 0#64) = m.readSize .q p := by
  rw [BitVec.add_zero]

private theorem snapshots_bind {base : Val} (call : Invocation base) :
    readLimbs (lowerEntry base call.cpu).mem (snapshotRegion call.cpu).base =
      readLimbs call.cpu.mem (call.cpu.regs.get .rdi) := by
  let m := (lowerEntry base call.cpu).mem
  let p := (snapshotRegion call.cpu).base
  let k := call.cpu.regs.get .rdi
  have w0 : m.readSize .q p = call.cpu.mem.readSize .q k :=
    (word_zero m p).symm.trans ((call.lower_snapshot_word 0).trans (word_zero call.cpu.mem k))
  have w1 : m.readSize .q (p + 8#64) = call.cpu.mem.readSize .q (k + 8#64) := call.lower_snapshot_word 1
  have w2 : m.readSize .q (p + 16#64) = call.cpu.mem.readSize .q (k + 16#64) := call.lower_snapshot_word 2
  have w3 : m.readSize .q (p + 24#64) = call.cpu.mem.readSize .q (k + 24#64) := call.lower_snapshot_word 3
  change readLimbs m p = readLimbs call.cpu.mem k
  simp only [readLimbs, w0, w1, w2, w3]

set_option maxHeartbeats 2400000 in
theorem LowerRun.encoding {base : Val} {call : Invocation base} {events answer} (computed : LowerRun call events answer) :
    toLE 32 answer.value = referenceBytes (toLE 32 order)
      (toLE 32 (readLimbs call.cpu.mem (call.cpu.regs.get .rdi)).value) (toLE 32 (radix ^ 2 % order)) := by
  let c := call.lower_input
  let s := c.cpu
  obtain ⟨modulus, left, right⟩ := c.initial
  have geometry : ProductGeometry base call.cpu s 56 72 120 := call.lower_geometry
  have leftPtr : (ScalarMul.X86_64.leftRegion s).base = (snapshotRegion call.cpu).base := by
    rw [geometry.left, snapshot_slice]
    rfl
  have rightPtr : (ScalarMul.X86_64.rightRegion s).base = (poolRegion base).base + 72#64 := by
    rw [geometry.right]
    rfl
  rw [geometry.table] at modulus
  rw [leftPtr] at left
  rw [rightPtr] at right
  have ml : (readLimbs s.mem (poolRegion base).base).value = order :=
    (congrArg Crypto.P256.ModAdd.Words.value call.lower_modulus_limbs).trans order_words
  have rl : (readLimbs s.mem ((poolRegion base).base + 72#64)).value = radix ^ 2 % order :=
    (congrArg Crypto.P256.ModAdd.Words.value call.lower_right_limbs).trans radix_squared_words
  have input : readLimbs s.mem (snapshotRegion call.cpu).base = readLimbs call.cpu.mem (call.cpu.regs.get .rdi) :=
    snapshots_bind call
  have result : toLE 32 answer.value = referenceBytes
    (toLE 32 (Crypto.P256.ModMul.X86_64.initialModulus (ScalarMul.X86_64.reordered s)))
    (toLE 32 (Crypto.P256.ModMul.X86_64.initialLeft (ScalarMul.X86_64.reordered s)))
    (toLE 32 (Crypto.P256.ModMul.X86_64.initialRight (ScalarMul.X86_64.reordered s))) := computed.value.value
  rwa [modulus, left, right, ml, rl, input] at result

end Crypto.Ed25519.ScalarReduce.X86_64
