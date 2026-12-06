import Proofs.Ed25519ScalarReduce.RISCVPrefixGrants
import Proofs.Ed25519PublicKey.RISCV64SegmentFromText

namespace Crypto.Ed25519.ScalarReduce.RISCV64

set_option maxRecDepth 8192
set_option maxHeartbeats 4200000

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.SHA512Block.RISCV64 (SegmentAccess SeedPhase)
open Crypto.Ed25519.PublicKey.RISCV64 (segmentFromLoadedText)
open Crypto.Keccak256 (byteLength)

structure FirstRAM (base : Addr) (s : CPU) : Prop where
  text : RAMWindow base (byteLength image + 2)
  input : RAMWindow (inputRegion s).base 64
  stack : RAMWindow (stackRegion s).base 272

private def snapshotAccesses (s : CPU) (i : Nat) : List Access :=
  [.read ((inputRegion s).base + BitVec.ofNat 64 (8 * i)) .double,
    .write ((localRegion s).base + BitVec.ofNat 64 (8 * i)) .double]

private theorem Invocation.snapshot_events {base : Addr} (call : Invocation base) (n : Nat) :
    dataEvents (snapshots n) (captured call.cpu) = (List.range n).flatMap (snapshotAccesses call.cpu) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [snapshots_append, dataEvents_append, ih, List.range_succ, List.flatMap_append, copy_events]
    have sp : (execute (snapshots n) (captured call.cpu)).reg 2 = (localRegion call.cpu).base :=
      (snapshots_keeps _ _ 2 (by decide)).trans call.captured_fields.stack
    have inp : (execute (snapshots n) (captured call.cpu)).reg 10 = call.cpu.reg 10 :=
      (snapshots_keeps _ _ 10 (by decide)).trans call.captured_fields.input
    simp only [sourceAddress, sp, inp, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl

private theorem execute_concat (a b : List Op) (s : CPU) : execute (a ++ b) s = execute b (execute a s) :=
  List.foldl_append

private theorem setup_events {base : Addr} (call : Invocation base) :
    dataEvents setup call.cpu = dataEvents (callerEnter 128) call.cpu ++
      (List.range 8).flatMap (snapshotAccesses call.cpu) := by
  rw [setup_shape, dataEvents_append, dataEvents_append, execute_concat]
  have moves (s : CPU) : dataEvents capture s = [] := rfl
  rw [moves, List.append_nil]
  change dataEvents (callerEnter 128) call.cpu ++ dataEvents (snapshots 8) (captured call.cpu) = _
  rw [call.snapshot_events]

private theorem first_events {base : Addr} (call : Invocation base) :
    dataEvents Fragment.first.code call.cpu = dataEvents setup call.cpu := by
  have args (s : CPU) : dataEvents mulLowerArgs s = [] := rfl
  have jumpOnly (d : Addr) (s : CPU) : dataEvents [jump d] s = [] := rfl
  unfold Fragment.code
  rw [dataEvents_append, dataEvents_append, args, jumpOnly, List.append_nil, List.append_nil]

private theorem first_data {base : Addr} (call : Invocation base) (ram : FirstRAM base call.cpu)
    (a : Access) (hit : a ∈ dataEvents Fragment.first.code call.cpu) :
    a.permitted call.cpu.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
  rw [first_events, setup_events, List.mem_append] at hit
  rcases hit with enter | copied
  · rw [caller_enter_data] at enter
    obtain ⟨slot, present, rfl⟩ := List.mem_map.mp enter
    have checked : frameSlots.all (fun slot => decide (slot.index < 13)) = true := by decide +kernel
    have range : slot.index < 13 := of_decide_eq_true (List.all_eq_true.mp checked slot present)
    have stack : reservedStack call.cpu 128 = (stackRegion call.cpu).base + BitVec.ofNat 64 32 := by
      change call.cpu.reg 2 - 240#64 = call.cpu.reg 2 - 272#64 + 32#64
      bv_omega
    change (Access.write (reservedStack call.cpu 128 + savedOffset 128 slot) .double).permitted call.cpu.mem = true ∧
      RAMWindow (reservedStack call.cpu 128 + savedOffset 128 slot) 8
    rw [stack, savedOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
    have fit : 32 + (128 + 8 * slot.index) + 8 ≤ 272 := by omega
    exact ⟨write_grant _ _ call.stack.valid call.stack_base_alignment call.stackWrite _ (by omega) fit,
      ram.stack.offset fit (by decide)⟩
  · obtain ⟨i, inside, access⟩ := List.mem_flatMap.mp copied
    have iFits := List.mem_range.mp inside
    simp only [snapshotAccesses, List.mem_cons, List.not_mem_nil, or_false] at access
    rcases access with rfl | rfl
    · have fit : 8 * i + 8 ≤ 64 := by omega
      exact ⟨read_grant _ _ call.input.valid call.inputAligned call.input.read _ (by omega) fit,
        ram.input.offset (size := 8) fit (by decide)⟩
    · have loc : (localRegion call.cpu).base + BitVec.ofNat 64 (8 * i) =
          (stackRegion call.cpu).base + BitVec.ofNat 64 (32 + 8 * i) := by
        change (stackRegion call.cpu).base + BitVec.ofNat 64 32 + BitVec.ofNat 64 (8 * i) = _
        rw [BitVec.ofNat_add, BitVec.add_assoc]
      change (Access.write ((localRegion call.cpu).base + BitVec.ofNat 64 (8 * i)) .double).permitted call.cpu.mem = true ∧
        RAMWindow ((localRegion call.cpu).base + BitVec.ofNat 64 (8 * i)) 8
      rw [loc]
      have fit : 32 + 8 * i + 8 ≤ 272 := by omega
      exact ⟨write_grant _ _ call.stack.valid call.stack_base_alignment call.stackWrite _ (by omega) fit,
        ram.stack.offset fit (by decide)⟩

theorem first_fragment_state (s : CPU) : execute Fragment.first.code s = lowerEntry s := by
  change execute ((setup ++ mulLowerArgs) ++ [CallSite.lowerProduct.op]) s = lowerEntry s
  rw [execute_concat, execute_concat, capture_and_copy]
  rfl

private theorem first_image_packed : ∀ c ∈ Fragment.first.chunks, ChunkPacked c := by
  unfold ChunkPacked
  decide +kernel

theorem Invocation.first_sail {base : Addr} (call : Invocation base) (ram : FirstRAM base call.cpu) :
    SeedPhase call.cpu (lowerEntry call.cpu) := by
  have packed := first_image_packed
  have load : loaded ([] ++ Fragment.first.chunks ++ image.drop Fragment.first.code.length) base call.cpu := by
    rw [List.nil_append]
    change loaded (image.take Fragment.first.code.length ++ image.drop Fragment.first.code.length) base call.cpu
    rw [List.take_append_drop]
    exact call.code .entry
  have entryPC : call.cpu.pc = base + BitVec.ofNat 64 (byteLength []) := by
    simp [byteLength, call.entry]
  have even : call.cpu.pc.toNat % 2 = 0 := call.entry.symm ▸ call.codeAlign
  have place : SegmentAccess Fragment.first.chunks Fragment.first.code call.cpu (execute Fragment.first.code call.cpu) :=
    segmentFromLoadedText base [] Fragment.first.chunks (image.drop Fragment.first.code.length) Fragment.first.code
      entryPC even load (byteLength image + 2) ram.text (call.executable .entry)
      (by decide +kernel) packed (fun a h => (first_data call ram a h).1) (fun a h => (first_data call ram a h).2)
  rw [← first_fragment_state]
  exact Fragment.first.retire place

end Crypto.Ed25519.ScalarReduce.RISCV64
