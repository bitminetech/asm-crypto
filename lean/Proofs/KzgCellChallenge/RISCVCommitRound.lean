import Proofs.KzgCellChallenge.RISCVControl
import Proofs.KzgCellChallenge.RISCVResources

namespace Crypto.Kzg.CellChallenge.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.Baseline
open Crypto.Poly1305.RISCV64 (Op execute DataGrants dataEvents data_grants_of_events)
open Crypto.HMACSHA256 (regionSlice)

def commitmentOffset (i : Nat) : Nat := 72 + 48 * i

def commitmentDest {image : Image} {base : Addr} (c : Invocation image base) (i : Nat) : Addr :=
  c.cpu.reg 12#5 + BitVec.ofNat 64 (commitmentOffset i)

def commitmentSource {image : Image} {base : Addr} {c : Invocation image base}
    (i : Fin c.args.commitments.size) : Region := ⟨c.request.pointers[i], 48⟩

theorem commitment_in {image : Image} {base : Addr} {c : Invocation image base}
    (i : Fin c.args.commitments.size) :
    commitmentSource i ∈ c.request.shared := by
  unfold commitmentSource RequestLayout.shared
  apply List.mem_append_right
  apply List.mem_map.mpr
  refine ⟨c.request.pointers[i], ?_, rfl⟩
  have point : i.val < c.request.pointers.toList.length := by simpa using i.isLt
  simpa using (List.getElem_mem (l := c.request.pointers.toList) point)

theorem commitment_span {image : Image} {base : Addr} {c : Invocation image base}
    (i : Fin c.args.commitments.size) :
    ByteSpan c.cpu.mem (commitmentSource i).base ⟨c.args.commitments[i].toArray⟩ := by
  intro j
  have bound : j.val < 48 := by simpa only [ByteArray.size, Vector.size_toArray] using j.isLt
  rw [getElem!_pos (⟨c.args.commitments[i].toArray⟩ : ByteArray) j.val j.isLt]
  exact c.encoded.commitment i ⟨j.val, bound⟩

theorem commitment_args_events (s : CPU) :
    dataEvents commitmentArgs s =
      [.read (s.reg 18#5 + 8#64) .double, .read (selectedAddress s 8#64) .double] := by
  simp (config := {decide := true}) [dataEvents, commitmentArgs, selectedAddress, requestAddress, scalar, liftInstruction,
    Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses, Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Width.load]

theorem commitment_slot {image : Image} {base : Addr} {c : Invocation image base} {s : CPU}
    (view : MemoryView c s.mem) (request : s.reg 18#5 = c.request.base)
    (i : Fin c.args.commitments.size) (index : s.reg 23#5 = BitVec.ofNat 64 i.val) :
    selectedAddress s 8#64 = c.request.table + BitVec.ofNat 64 (8 * i.val) := by
  have header : s.mem.read64 (s.reg 18#5 + 8#64) = c.request.table := by
    rw [request]
    exact view.requestWord 1
  rw [selectedAddress, requestAddress, header, index, BitVec.shiftLeft_eq_mul_twoPow, BitVec.ofNat_mul]
  bv_omega

theorem commit_ready {image : Image} {base : Addr} {c : Invocation image base} {s : CPU}
    (view : MemoryView c s.mem) (request : s.reg 18#5 = c.request.base)
    (i : Fin c.args.commitments.size) (index : s.reg 23#5 = BitVec.ofNat 64 i.val)
    (cursor : s.reg 22#5 = commitmentDest c i.val) :
    let copy := execute commitmentArgs s
    DataGrants commitmentArgs s ∧ CopyRights copy 6 ∧
      copy.reg 14#5 = (commitmentSource i).base ∧ copy.reg 22#5 = commitmentDest c i.val ∧
      copy.reg 15#5 = 48#64 := by
  let table : Region := ⟨c.request.table, 8 * c.args.commitments.size⟩
  let work := c.args.work (c.cpu.reg 12#5)
  let src := commitmentSource i
  have member : c.request.request ∈ shared c.request (codeRegions image base (c.cpu.reg 12#5)) := by
    simp [shared, RequestLayout.shared]
  have tableMem₀ : table ∈ c.request.shared := by simp [table, RequestLayout.shared]
  have tableMem : table ∈ shared c.request (codeRegions image base (c.cpu.reg 12#5)) := List.mem_append_left _ tableMem₀
  have sourceMem : src ∈ shared c.request (codeRegions image base (c.cpu.reg 12#5)) := List.mem_append_left _ (commitment_in i)
  have writable : work ∈ exclusive c.args (c.cpu.reg 10#5) (c.cpu.reg 12#5) (frame c.cpu) := by
    simp [work, exclusive]
  have reqAligned : c.request.base.toNat % 8 = 0 :=
    c.geometry.aligned c.request.request (List.mem_append_left _ (by simp [RequestLayout.shared]))
  have tableAligned := c.geometry.aligned table (List.mem_append_left _ tableMem₀)
  have slot := commitment_slot view request i index
  have room : 8 * i.val + 8 ≤ table.bytes := by change _ ≤ 8 * _; have := i.isLt; omega
  have readPtr := (view.word tableMem (8 * i.val) room).trans (c.encoded.pointers i)
  have effect := commit_arguments s
  have nextSource : (execute commitmentArgs s).reg 14#5 = src.base := by
    rw [effect.2.1, slot]
    exact readPtr
  have nextDest : (execute commitmentArgs s).reg 22#5 = commitmentDest c i.val := effect.2.2.2.1.trans cursor
  refine ⟨?_, ?_, nextSource, nextDest, effect.2.2.1⟩
  · apply data_grants_of_events
    rw [commitment_args_events, slot, request]
    intro a dep
    simp only [List.mem_cons, List.not_mem_nil, or_false] at dep
    rcases dep with rfl | rfl
    · simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
      exact ⟨aligned_address _ 8 reqAligned (by decide),
        view.read member 8 8 (by change _ ≤ 56; decide)⟩
    · simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
      exact ⟨aligned_address _ _ tableAligned (by omega),
        view.read tableMem (8 * i.val) 8 room⟩
  · have preserved : MemoryView c (execute commitmentArgs s).mem := effect.2.2.2.2.symm ▸ view
    have copyFit : commitmentOffset i.val + 8 * 6 ≤ work.bytes := by
      change _ ≤ workExtent _ _
      unfold commitmentOffset workExtent inputExtent
      have := i.isLt
      omega
    have srcAlign := c.geometry.aligned src (List.mem_append_left _ (commitment_in i))
    have dstAlign := c.geometry.aligned work (List.mem_append_right _ writable)
    apply copy_rights preserved sourceMem writable 0 (commitmentOffset i.val) 6 (by change 48 ≤ 48; decide) copyFit
      srcAlign dstAlign (by decide) (by unfold commitmentOffset; omega) _ nextDest
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using nextSource

end Crypto.Kzg.CellChallenge.RISCV64
