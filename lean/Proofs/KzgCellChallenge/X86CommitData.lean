import Proofs.KzgCellChallenge.X86Control
import Proofs.KzgCellChallenge.X86LocalRights

namespace Crypto.Kzg.CellChallenge.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Kzg.Challenge.X86_64 (one_access)
open Crypto.Keccak256 (byteLength)

def commitmentOffset (i : Nat) : Nat := 72 + 48 * i

def commitmentDest {image : Image} {base : Val} (c : Invocation image base) (i : Nat) : Val :=
  c.cpu.regs.get .rdx + BitVec.ofNat 64 (commitmentOffset i)

def commitmentSource {image : Image} {base : Val} {c : Invocation image base}
    (i : Fin c.args.commitments.size) : Region := ⟨c.request.pointers[i], 48⟩

theorem commitment_in {image : Image} {base : Val} {c : Invocation image base}
    (i : Fin c.args.commitments.size) :
    commitmentSource i ∈ shared c.request (codeRegions image base c.cpu) := by
  apply List.mem_append_left
  unfold commitmentSource RequestLayout.shared
  apply List.mem_append_right
  apply List.mem_map.mpr
  refine ⟨c.request.pointers[i], ?_, rfl⟩
  have point : i.val < c.request.pointers.toList.length := by simpa using i.isLt
  simpa using (List.getElem_mem (l := c.request.pointers.toList) point)

theorem commitment_span {image : Image} {base : Val} {c : Invocation image base}
    (i : Fin c.args.commitments.size) :
    ByteSpan (byteView c.cpu.mem) (commitmentSource i).base ⟨c.args.commitments[i].toArray⟩ := by
  intro j
  have bound : j.val < 48 := by simpa only [ByteArray.size, Vector.size_toArray] using j.isLt
  rw [getElem!_pos (⟨c.args.commitments[i].toArray⟩ : ByteArray) j.val j.isLt]
  exact c.encoded.commitment i ⟨j.val, bound⟩

theorem commitment_slot {image : Image} {base : Val} {c : Invocation image base} {s : Cpu}
    (view : View c s.mem) (request : s.regs.get .rbp = c.request.base)
    (i : Fin c.args.commitments.size) (index : s.regs.get .r15 = BitVec.ofNat 64 i.val) :
    tableEntry s 8#64 = c.request.table + BitVec.ofNat 64 (8 * i.val) := by
  have header : tableAddress s 8#64 = c.request.table := by
    rw [tableAddress, request]
    exact view.requestWord 1
  rw [tableEntry, header, index, BitVec.ofNat_mul]
  bv_omega

theorem commitment_selected {image : Image} {base : Val} {c : Invocation image base} {s : Cpu}
    (view : View c s.mem) (request : s.regs.get .rbp = c.request.base)
    (i : Fin c.args.commitments.size) (index : s.regs.get .r15 = BitVec.ofNat 64 i.val) :
    indexedValue s 8#64 = (commitmentSource i).base := by
  let table : Region := ⟨c.request.table, 8 * c.args.commitments.size⟩
  have member : table ∈ shared c.request (codeRegions image base c.cpu) := by
    apply List.mem_append_left
    simp [table, RequestLayout.shared]
  have room : 8 * i.val + 8 ≤ table.bytes := by change _ ≤ 8 * _; have := i.isLt; omega
  rw [indexedValue, commitment_slot view request i index]
  exact (view.word member _ room).trans ((byteView_read64 _ _).trans (c.encoded.pointers i))

def commitSetup (s : Cpu) : Cpu := run loadCommitment s

theorem commit_setup_positions {image : Image} {base : Val} {c : Invocation image base} {s : Cpu}
    (view : View c s.mem) (request : s.regs.get .rbp = c.request.base)
    (i : Fin c.args.commitments.size) (index : s.regs.get .r15 = BitVec.ofNat 64 i.val)
    (atSetup : s.rip = base + 158#64) (live : s.ms = none) :
    let out := commitSetup s
    out.rip = base + 171#64 ∧ out.regs.get .rcx = 48#64 ∧
      out.regs.get .rsi = (commitmentSource i).base ∧ out.mem = s.mem ∧
      out.flags = s.flags ∧ out.ms = none ∧
      ∀ r, r ≠ .rcx → r ≠ .rsi → out.regs.get r = s.regs.get r := by
  rw [commitSetup, commitment_arguments _ live, commitment_selected view request i index]
  refine ⟨?_, ?_, ?_, rfl, rfl, live, ?_⟩
  · rw [atSetup]
    bv_omega
  · simp only [Regs.get_set_same]
  · simp [Regs.get_set_same, Regs.get_set_ne]
  · intro r notCount notSource
    simp [Regs.get_set_ne, Ne.symm notCount, Ne.symm notSource]

theorem commitment_ready {image : Image} {base : Val} {c : Invocation image base} {s : Cpu}
    (view : View c s.mem) (request : s.regs.get .rbp = c.request.base)
    (i : Fin c.args.commitments.size) (index : s.regs.get .r15 = BitVec.ofNat 64 i.val)
    (atSetup : s.rip = base + 158#64) (live : s.ms = none) :
    Ready c.authority s loadCommitment := by
  let table : Region := ⟨c.request.table, 8 * c.args.commitments.size⟩
  have tableMem : table ∈ shared c.request (codeRegions image base c.cpu) := by
    apply List.mem_append_left
    simp [table, RequestLayout.shared]
  have requestMem : c.request.request ∈ shared c.request (codeRegions image base c.cpu) := by
    simp [shared, RequestLayout.shared]
  have room : 8 * i.val + 8 ≤ table.bytes := by change _ ≤ 8 * _; have := i.isLt; omega
  let first := step (loadQ .rsi .rbp 8#64 4) s
  let second := step (tableLoad .rsi) first
  have firstEffect := load_effect s .rsi .rbp 8#64 4 live
  have firstLive : first.ms = none := congrArg Cpu.ms firstEffect |>.trans live
  have firstPC : first.rip = base + 162#64 := by
    change (step _ _).rip = _
    rw [firstEffect, atSetup]
    bv_omega
  have secondEffect := table_load first .rsi firstLive
  have secondLive : second.ms = none := congrArg Cpu.ms secondEffect |>.trans firstLive
  have secondPC : second.rip = base + 166#64 := by
    change (step _ _).rip = _
    rw [secondEffect, firstPC]
    bv_omega
  have selected : first.regs.get .rsi + first.regs.get .r15 * 8#64 =
      table.base + BitVec.ofNat 64 (8 * i.val) := by
    change (step _ _).regs.get .rsi + (step _ _).regs.get .r15 * 8#64 = _
    rw [firstEffect]
    simpa [Regs.get_set_same, Regs.get_set_ne, tableEntry, tableAddress] using commitment_slot view request i index
  change Ready c.authority s [loadQ .rsi .rbp 8#64 4, tableLoad .rsi, countLoad 48#64]
  apply ready_read_word c (off := 158) atSetup (by decide) live requestMem 8 (by change 8 + 8 ≤ 56; decide)
  · simp [observes, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Size.bytes, loadQ, Ea.addr, Ea.offset, request, RequestLayout.request]
  change Ready c.authority first [tableLoad .rsi, countLoad 48#64]
  apply ready_read_word c (off := 162) firstPC (by decide) firstLive tableMem (8 * i.val) room
  · simp [observes, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Size.bytes, tableLoad, Ea.addr, Ea.offset, Scale.toVal, selected]
  change Ready c.authority second [countLoad 48#64]
  exact ready_none c (off := 166) secondPC (by decide) secondLive rfl trivial

end Crypto.Kzg.CellChallenge.X86_64
